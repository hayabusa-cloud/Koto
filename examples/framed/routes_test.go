// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package framed_test

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"math/big"
	"slices"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/sock"
	"code.hybscloud.com/urex"
	"code.hybscloud.com/uring"
	"code.hybscloud.com/zh2"
	"code.hybscloud.com/zqic"
)

// Pass a complete request through both HTTP/2 engines. The in-memory
// binding accepts each output and returns the exact writable ticket.
func transferBid(t *testing.T, bid byte) byte {
	t.Helper()
	var body []byte
	server, err := zh2.NewConn(zh2.ServerRole, zh2.Options{
		OnData: func(_ zh2.StreamRef, b zh2.DataChunk, _ bool) { body = append(body, b.Bytes()...) },
	})
	if err != nil {
		t.Fatal(err)
	}
	defer server.Abort(zh2.ErrClosed)
	client, err := zh2.NewConn(zh2.ClientRole, zh2.Options{})
	if err != nil {
		t.Fatal(err)
	}
	defer client.Abort(zh2.ErrClosed)
	for _, side := range []*zh2.Conn{server, client} {
		if err := side.Start(); err != nil {
			t.Fatal(err)
		}
	}
	stream, head, err := client.Request([]zh2.Header{
		{Name: ":method", Value: "POST"}, {Name: ":scheme", Value: "http"},
		{Name: ":authority", Value: "table.test"}, {Name: ":path", Value: "/bid"},
	}, false)
	if err != nil {
		t.Fatal(err)
	}
	data, err := stream.SendData([]byte{bid}, true)
	if err != nil {
		t.Fatal(err)
	}
	for {
		out, err := client.NextOutput()
		if err == iox.ErrWouldBlock {
			break
		}
		if err != nil {
			t.Fatal(err)
		}
		if ok, err := out.Ready(); err != nil || !ok {
			t.Fatal("stale HTTP/2 output", err)
		}
		wire := slices.Clone(out.Bytes())
		if err := out.Accept(); err != nil {
			t.Fatal(err)
		}
		if err := out.Advance(len(wire), nil); err != nil {
			t.Fatal(err)
		}
		n, err := server.Input(wire, 8)
		if n != len(wire) || (err != nil && err != iox.ErrWouldBlock) {
			t.Fatal("HTTP/2 input", n, err)
		}
	}
	for _, ticket := range []zh2.Ticket{head, data} {
		res, ok := ticket.Observe()
		if !ok || !res.Done || !res.Released || res.Err != nil {
			t.Fatal("HTTP/2 command", res)
		}
		if err := ticket.Return(); err != nil {
			t.Fatal(err)
		}
	}
	if len(body) != 1 {
		t.Fatalf("bid body %x", body)
	}
	return body[0]
}

// The browser hosts share a relay. Each two-byte datagram names an
// exchange in this round. Copy the callback's borrowed bytes immediately.
type inbox struct{ packets [][]byte }

func (b *inbox) OnDatagram(_ *zqic.ConnState, data []byte) {
	b.packets = append(b.packets, slices.Clone(data))
}
func (*inbox) OnConnection(*zqic.ConnState)                              {}
func (*inbox) OnStream(*zqic.ConnState, zqic.StreamID)                   {}
func (*inbox) OnStreamData(*zqic.ConnState, zqic.StreamID, []byte, bool) {}
func (*inbox) OnStreamReset(*zqic.ConnState, zqic.StreamID, uint64)      {}
func (*inbox) OnStopSending(*zqic.ConnState, zqic.StreamID, uint64)      {}
func (*inbox) OnConnectionClose(*zqic.ConnState, uint64, []byte)         {}

type replyRoute struct {
	rt       *urex.Runtime
	sender   *zqic.ApplicationFlight
	receiver inbox
}

func (q *replyRoute) receive(t *testing.T, edge byte) byte {
	t.Helper()
	wait(t, q.rt, "QUIC reply", func() bool { return len(q.receiver.packets) > 0 })
	payload := q.receiver.packets[0]
	q.receiver.packets = q.receiver.packets[1:]
	if len(payload) != 2 || payload[0] != edge {
		t.Fatalf("edge %d received %x", edge, payload)
	}
	return payload[1]
}

func openReplies(t *testing.T) *replyRoute {
	t.Helper()
	var ends [2]*zqic.Service
	for i := range ends {
		svc, err := zqic.NewService(zqic.ServiceConfig{
			EndpointConfig: zqic.EndpointConfig{Capacity: 1, LocalCIDLength: 8},
			Receives:       1, MaxPacket: 1500, OnError: func(_ zqic.ConnRef, err error) { t.Errorf("QUIC: %v", err) },
		})
		if err != nil {
			t.Fatal(err)
		}
		ends[i] = svc
		t.Cleanup(svc.Close)
	}
	opts := urex.DefaultRuntimeOptions()
	opts.Options = []func(*uring.Options){func(o *uring.Options) {
		o.Entries = uring.EntriesPico
		o.ReadBufferNum = 2 * o.Entries
		o.LockedBufferMem = uring.BufferSizeLarge
	}}
	rt, err := urex.NewRuntime(urex.Apply(urex.NoopHandler{}, ends[0].Middleware(), ends[1].Middleware()), opts)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := rt.Shutdown(); err != nil {
			t.Error(err)
		}
	})
	for _, svc := range ends {
		fd, err := sock.NewNetUDPSocket(false)
		if err != nil {
			t.Fatal(err)
		}
		if err = fd.Bind(sock.NewSockaddrInet4([4]byte{127, 0, 0, 1}, 0)); err == nil {
			err = svc.BindFD(fd.FD().Raw())
		}
		if err != nil {
			_ = fd.Close()
			t.Fatal(err)
		}
	}
	q := &replyRoute{rt: rt}
	configs := roundTLS(t)
	params := zqic.DefaultTransportParams()
	params.MaxUDPPayloadSize, params.MaxDatagramFrameSize = 1200, 1200
	var ready bool
	for i, role := range []zqic.Role{zqic.ServerRole, zqic.ClientRole} {
		handler := new(inbox)
		if i == 1 {
			handler = &q.receiver
		}
		opening, err := zqic.PrepareOpening(zqic.OpeningConfig{
			Role: role, TLS: configs[i], Params: &params, LocalCIDLength: 8, Handler: handler,
			OnEstablished: func(ref zqic.ConnRef, state zqic.PeerState) {
				f, ok := ref.Flight()
				if !ok || state.NegotiatedProtocol != "koto-round" {
					t.Fatal("missing round binding")
				}
				if role == zqic.ServerRole {
					q.sender = f
				} else {
					ready = true
				}
			},
		})
		if err != nil {
			t.Fatal(err)
		}
		if i == 0 {
			_, err = ends[0].Accept(opening)
		} else {
			_, err = ends[1].Dial(zqic.DatagramPath{Local: ends[1].LocalAddr(), Peer: ends[0].LocalAddr()}, opening)
		}
		if err != nil {
			_ = opening.Close()
			t.Fatal(err)
		}
	}
	if err := rt.Start(t.Context()); err != nil {
		t.Fatal(err)
	}
	wait(t, rt, "QUIC establishment", func() bool { return ready && q.sender != nil })
	return q
}

func roundTLS(t *testing.T) [2]*tls.Config {
	t.Helper()
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	now := time.Now()
	leaf := &x509.Certificate{SerialNumber: big.NewInt(1), DNSNames: []string{"table.test"}, NotBefore: now.Add(-time.Minute), NotAfter: now.Add(time.Hour)}
	der, err := x509.CreateCertificate(rand.Reader, leaf, leaf, &key.PublicKey, key)
	if err != nil {
		t.Fatal(err)
	}
	cert, err := x509.ParseCertificate(der)
	if err != nil {
		t.Fatal(err)
	}
	roots := x509.NewCertPool()
	roots.AddCert(cert)
	return [2]*tls.Config{
		{Certificates: []tls.Certificate{{Certificate: [][]byte{der}, PrivateKey: key}}, NextProtos: []string{"koto-round"}},
		{ServerName: "table.test", RootCAs: roots, NextProtos: []string{"koto-round"}},
	}
}

func TestRoundRoutes(t *testing.T) {
	q := openReplies(t)
	for i := byte(0); i < 2; i++ {
		rank := transferBid(t, i)
		payload := []byte{i, rank}
		if err := q.sender.QueueDatagram(payload); err != nil {
			t.Fatal(err)
		}
		clear(payload)
		if got := q.receive(t, i); got != i {
			t.Fatalf("delivered %d, want %d", got, i)
		}
	}
}
