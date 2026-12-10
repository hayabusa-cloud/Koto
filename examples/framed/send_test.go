// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package framed

import (
	"bytes"
	"context"
	"errors"
	"io"
	"net"
	"testing"
	"time"
	"unsafe"

	"code.hybscloud.com/urex"
	"code.hybscloud.com/uring"
)

// The handwritten plan uses the same concrete host and one address word.
type direct uint32

func (pc *direct) Step(h *Host) (uint64, bool, bool, error) {
	var n uint64
	var err error
	switch *pc {
	case 0:
		n, err = h.SendBool(true)
	case 1:
		n, err = h.CloseOutput()
	case 2:
		n, err = h.ReleasePayload()
	default:
		return 0, true, true, nil
	}
	if err != nil {
		return n, false, false, err
	}
	*pc++
	done := *pc == 3
	return n, done, done, nil
}

type machine interface {
	Step(*Host) (uint64, bool, bool, error)
}

type worker struct {
	machine  machine
	host     *Host
	returned bool
}

type handoff struct {
	host  *Host
	reply chan<- *worker
}

// The native owner runs each offered poll. Beyond admission, this sender
// needs its original host until its release instruction consumes the receipt.
func (w worker) serve(offers chan<- *worker, move <-chan handoff, stop <-chan struct{}) {
	defer close(offers)
	for {
		select {
		case offers <- &w:
		case grant := <-move:
			if grant.host != w.host && !w.returned {
				grant.reply <- nil
				continue
			}
			w.host = grant.host
			grant.reply <- &w
			return
		case <-stop:
			return
		}
	}
}

func take(move chan<- handoff, host *Host) *worker {
	reply := make(chan *worker)
	move <- handoff{host, reply}
	return <-reply
}

func (w *worker) expect(t *testing.T, wantErr error, wantDone bool) byte {
	t.Helper()
	n, value, done, err := w.machine.Step(w.host)
	if n != 0 || value != wantDone || done != wantDone || !errors.Is(err, wantErr) {
		t.Fatalf("poll returned (%d, %t, %t, %v), want done=%t, err=%v", n, value, done, err, wantDone, wantErr)
	}
	w.returned = done
	if done {
		return 'r'
	}
	if errors.Is(err, urex.ErrWouldBlock) {
		return 'w'
	}
	return 'a'
}

func wait(t *testing.T, rt *urex.Runtime, event string, ready func() bool) {
	t.Helper()
	until := time.Now().Add(10 * time.Second)
	for !ready() {
		if time.Now().After(until) {
			t.Fatalf("timed out waiting for %s", event)
		}
		if err := rt.Poll(); err != nil && !errors.Is(err, urex.ErrWouldBlock) {
			t.Fatal(err)
		}
	}
}

func runSend(t *testing.T, m machine, stop bool) {
	t.Helper()
	p, err := urex.NewPolicy(urex.PolicyOptions[int]{
		Residents: 1, Inbound: 1, Outbound: 1, Reservations: 8, ControlReservations: 1, Observations: 16,
		Budget:         urex.Resources{Bytes: 24584, Blocks: 3, Records: 1, Receipts: 1, Spans: 3, Requests: 4},
		ControlReserve: urex.Resources{Requests: 2},
	})
	if err != nil {
		t.Fatal(err)
	}
	f, err := urex.NewFramed(urex.FramedOptions{Residents: 1, Blocks: 2, Records: 1})
	if err != nil {
		t.Fatal(err)
	}
	opts := urex.DefaultRuntimeOptions()
	opts.Policy, opts.Framed = p, f
	opts.Options = []func(*uring.Options){func(o *uring.Options) {
		o.Entries, o.LockedBufferMem = uring.EntriesPico, 1<<18
	}}
	var rt *urex.Runtime
	h := &Host{Frames: f}
	events := new(urex.ServeMux)
	events.OnConnect(func(_ context.Context, c urex.Conn) { h.Endpoint, _ = rt.Endpoint(c) })
	rt, err = urex.NewRuntime(events, opts)
	if err != nil {
		t.Fatal(err)
	}
	if err := rt.Start(context.Background()); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := rt.Shutdown(); err != nil {
			t.Error(err)
		}
	})
	server, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer server.Close()
	if err := server.SetDeadline(time.Now().Add(10 * time.Second)); err != nil {
		t.Fatal(err)
	}
	if _, err := rt.Connect("tcp4", server.Addr().String()); err != nil {
		t.Fatal(err)
	}
	wait(t, rt, "connection", func() bool { return h.Endpoint != (urex.Endpoint{}) })
	peer, err := server.AcceptTCP()
	if err != nil {
		t.Fatal(err)
	}
	defer peer.Close()
	defer func() {
		if t.Failed() {
			_ = h.receipt.Return()
		}
	}()
	stopWorkers := make(chan struct{})
	defer close(stopWorkers)
	first := make(chan *worker)
	move := make(chan handoff)
	go (worker{machine: m, host: h}).serve(first, move, stopWorkers)
	settled := p.Stats().TargetsSettled
	(<-first).expect(t, nil, false) // The send has been admitted exactly once.
	alias := h.receipt
	(<-first).expect(t, nil, false) // Close the output frontier.
	(<-first).expect(t, urex.ErrWouldBlock, false)
	// Dispatch the header and the first block, leaving the final byte's
	// target published. No owner poll can dispatch it during the peer read.
	wait(t, rt, "header and first block", func() bool { return p.Stats().TargetsSettled >= settled+2 })
	if n, err := rt.Ring().WaitExtended(nil); n != 0 || err != nil {
		t.Fatalf("flush final target: completions=%d, err=%v", n, err)
	}
	if err := peer.SetReadDeadline(time.Now().Add(10 * time.Second)); err != nil {
		t.Fatal(err)
	}
	wire := make([]byte, 3+payloadSize)
	if _, err := io.ReadFull(peer, wire); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(wire[:3], []byte{254, 32, 1}) || !bytes.Equal(wire[3:], bytes.Repeat([]byte{1}, payloadSize)) {
		t.Fatal("peer received a different frame")
	}
	if stop {
		if err := f.Abort(h.Endpoint); err != nil {
			t.Fatal(err)
		}
	}
	s, ok := alias.Observe()
	if !ok || s.Done != stop || s.Released || (stop && (s.Written != 8192 || s.Err != urex.ErrClosed)) {
		t.Fatalf("before late completion: %+v, present=%t", s, ok)
	}
	if s := p.Stats().Used; s.Records != 1 || s.Receipts != 1 {
		t.Fatalf("missing outstanding record and receipt: %+v", s)
	}
	remoteHost := new(Host)
	if take(move, remoteHost) != nil {
		t.Fatal("left the I/O owner while the final target held the bytes")
	}
	arrival := take(move, h)
	if arrival == nil {
		t.Fatal("worker retaining the I/O owner was refused")
	}
	next := make(chan *worker)
	nextMove := make(chan handoff)
	go arrival.serve(next, nextMove, stopWorkers)
	if _, open := <-first; open {
		t.Fatal("retiring worker still offers polls")
	}
	successor := <-next
	client := startPollClient(t)
	pollForClient(t, client, successor, urex.ErrWouldBlock, false)
	if n := testing.AllocsPerRun(1000, func() {
		progress, value, done, err := successor.machine.Step(successor.host)
		if progress != 0 || value || done || err != urex.ErrWouldBlock {
			t.Fatal("pending native release changed its source outcome", progress, value, done, err)
		}
	}); n != 0 {
		t.Fatalf("pending native release allocated %v times per poll", n)
	}
	if err := alias.Return(); !errors.Is(err, urex.ErrWouldBlock) {
		t.Fatalf("early alias return: %v", err)
	}
	wait(t, rt, "receipt settlement", func() bool { s, ok := alias.Observe(); return ok && s.Done && s.Released })
	s, _ = alias.Observe()
	if s.Written != payloadSize || (stop && s.Err != urex.ErrClosed) || (!stop && s.Err != nil) {
		t.Fatalf("settled: %+v", s)
	}
	if take(nextMove, remoteHost) != nil {
		t.Fatal("left the receipt with the old host before the source returned it")
	}
	pollForClient(t, client, successor, nil, true)
	detached := take(nextMove, remoteHost)
	if detached == nil || detached.host != remoteHost {
		t.Fatal("returned sender could not leave the original host")
	}
	if _, open := <-next; open {
		t.Fatal("replaced worker still offers polls")
	}
	detached.expect(t, nil, true)
	if _, ok := alias.Observe(); ok || !errors.Is(alias.Return(), urex.ErrClosed) {
		t.Fatal("stale alias remained usable")
	}
	final := p.Stats().Used
	if final.Records != 0 || final.Receipts != 0 {
		t.Fatalf("retained charge after return: %+v", final)
	}
	t.Logf("peer=%d payload bytes, stop=%t, settled=%d, records=%d, receipts=%d, pending release=0 allocations", len(wire)-3, stop, s.Written, final.Records, final.Receipts)
}

func TestFramedSend(t *testing.T) {
	if runPollClient(t) {
		return
	}
	if unsafe.Sizeof(Send{}) != unsafe.Sizeof(direct(0)) {
		t.Fatal("generated and handwritten machine sizes differ")
	}
	t.Logf("each polling machine occupies %d bytes", unsafe.Sizeof(Send{}))
	for _, cut := range []struct {
		name string
		stop bool
	}{{"drain", false}, {"stop", true}} {
		t.Run("generated/"+cut.name, func(t *testing.T) { runSend(t, new(Send), cut.stop) })
		t.Run("direct/"+cut.name, func(t *testing.T) { runSend(t, new(direct), cut.stop) })
	}
}
