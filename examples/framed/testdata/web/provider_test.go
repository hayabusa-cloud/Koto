// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed_test

import (
	"crypto/rand"
	"slices"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/sock"
	"code.hybscloud.com/urex"
	"code.hybscloud.com/uring"
	"code.hybscloud.com/zh3"
	"code.hybscloud.com/zh3/webtransport"
	"code.hybscloud.com/zws"
)

func TestAwardWeb(t *testing.T) {
	providers{socketBid, webReplies}.compare(t, "web")
}

// Feed the masked request to a WebSocket server in two pieces.
func socketBid(t *testing.T, bid byte) byte {
	t.Helper()
	client, err := zws.NewConn(zws.ClientRole, zws.Options{Mask: func() ([4]byte, error) {
		var mask [4]byte
		_, err := rand.Read(mask[:])
		return mask, err
	}})
	if err != nil {
		t.Fatal(err)
	}
	defer client.Abort(zws.ErrClosed)
	const item = "meadow/lantern/"
	var body []byte
	server, err := zws.NewConn(zws.ServerRole, zws.Options{AssemblyBytes: len(item) + 1, OnMessage: func(_ *zws.Conn, m zws.Message) {
		body = append(body, m.Payload...)
	}})
	if err != nil {
		t.Fatal(err)
	}
	defer server.Abort(zws.ErrClosed)
	ticket, err := client.Send(zws.OpBinary, append([]byte(item), bid))
	if err != nil {
		t.Fatal(err)
	}
	out, err := client.NextOutput()
	if err != nil {
		t.Fatal(err)
	}
	wire := slices.Clone(out.Bytes())
	if err := out.Accept(); err != nil {
		t.Fatal(err)
	}
	if err := out.Advance(len(wire), nil); err != nil {
		t.Fatal(err)
	}
	if res, ok := ticket.Observe(); !ok || !res.Done || !res.Released || res.Err != nil {
		t.Fatal("WebSocket send", res)
	}
	if err := ticket.Return(); err != nil {
		t.Fatal(err)
	}
	// Resume seven bytes into the payload. The next span uses the rotated
	// key on one complete word and the byte loop on the final bid.
	cut := len(wire) - 9
	for i, part := range [][]byte{wire[:cut], wire[cut:]} {
		for {
			n, err := server.Input(part, 2)
			// A parser yield keeps the unconsumed suffix with this caller.
			if iox.IsMore(err) && n > 0 && n < len(part) {
				part = part[n:]
				continue
			}
			if n != len(part) || (i == 0 && !iox.IsWouldBlock(err)) || (i == 1 && err != nil) {
				t.Fatal("WebSocket input", i, n, err)
			}
			break
		}
	}
	if len(body) != len(item)+1 || string(body[:len(item)]) != item {
		t.Fatalf("bid body %x", body)
	}
	return body[len(item)]
}

func webReplies(t *testing.T) (func([]byte) error, func(*testing.T, byte) byte) {
	t.Helper()
	b, err := zh3.NewBinding(zh3.Options{Connections: 2})
	if err != nil {
		t.Fatal(err)
	}
	opts := urex.DefaultRuntimeOptions()
	opts.Options = []func(*uring.Options){func(o *uring.Options) {
		o.Entries = uring.EntriesPico
		o.LockedBufferMem = 1 << 18
	}}
	rt, err := urex.NewRuntime(b.Middleware()(urex.NoopHandler{}), opts)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := rt.Shutdown(); err != nil {
			t.Error(err)
		}
	})
	fd, err := sock.NewNetUDPSocket(false)
	if err != nil {
		t.Fatal(err)
	}
	if err = fd.Bind(sock.NewSockaddrInet4([4]byte{127, 0, 0, 1}, 0)); err == nil {
		err = b.BindFD(fd.FD().Raw())
	}
	if err != nil {
		_ = fd.Close()
		t.Fatal(err)
	}
	tls := roundTLS(t)
	for _, cfg := range tls {
		cfg.NextProtos = []string{"h3"}
	}
	var sender webtransport.Session
	var connected, accepted bool
	server, err := b.Prepare(zh3.Config{Server: true, TLS: tls[0],
		WebTransport: &webtransport.Handler{
			Allow:     func(path, origin string) bool { return path == "/round" && origin == "https://table.test" },
			OnSession: func(s webtransport.Session) { sender = s; accepted = true },
		},
		OnHeaders: func(x zh3.Exchange, _ []zh3.Field, trailer bool) {
			if !trailer {
				if err := x.Headers([]zh3.Field{{Name: ":status", Value: "200"}}, nil); err != nil {
					t.Fatal(err)
				}
			}
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err = b.Accept(server); err != nil {
		t.Fatal(err)
	}
	var packets [][]byte
	client, err := b.Prepare(zh3.Config{TLS: tls[1],
		OnSettings: func(c *zh3.Conn, s zh3.Settings) {
			if !s.Connect || !s.WebTransport || !s.Datagram {
				t.Fatal("missing session settings")
			}
			_, err := c.Request([]zh3.Field{
				{Name: ":method", Value: "CONNECT"}, {Name: ":protocol", Value: "webtransport-h3"},
				{Name: ":scheme", Value: "https"}, {Name: ":authority", Value: "table.test"},
				{Name: ":path", Value: "/round"}, {Name: "origin", Value: "https://table.test"},
			}, nil)
			if err != nil {
				t.Fatal(err)
			}
		},
		WebTransport: &webtransport.Handler{
			OnSession:  func(webtransport.Session) { connected = true },
			OnDatagram: func(_ webtransport.Session, p []byte) { packets = append(packets, slices.Clone(p)) },
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err = b.Dial(b.LocalAddr(), client); err != nil {
		t.Fatal(err)
	}
	if err := rt.Start(t.Context()); err != nil {
		t.Fatal(err)
	}
	wait(t, rt, "WebTransport session", func() bool { return accepted && connected })
	return sender.Datagram, func(t *testing.T, edge byte) byte {
		wait(t, rt, "WebTransport reply", func() bool { return len(packets) > 0 })
		p := packets[0]
		packets = packets[1:]
		if len(p) != 2 || p[0] != edge {
			t.Fatalf("edge %d received %x", edge, p)
		}
		return p[1]
	}
}
