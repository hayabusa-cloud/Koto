// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package server

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"runtime"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/custody"
	"code.hybscloud.com/koto/player"
	"code.hybscloud.com/urex"
)

// The reference uses the same provider with independent control flow.
type direct struct{ phase int }

func (d *direct) step(h *owner) (Report, bool) {
	var r Report
	var err error
	switch d.phase {
	case 0, 2:
		r.Progress, err = h.send(d.phase == 0)
	case 1, 3:
		var again bool
		again, r.Progress, err = h.recv()
		if again {
			r.Value = 1
		}
	case 4:
		r.Progress, err = h.end()
	case 5:
		r.Progress, err = h.release()
		r.Done = err == nil
	default:
		return Report{}, false
	}
	if err == nil {
		d.phase++
	}
	r.Blocked = err == iox.ErrWouldBlock
	r.Failed = err != nil && !r.Blocked
	return r, true
}

func servePlayer(ctx context.Context, address string) (err error) {
	session, w, err := player.Open(ctx, map[string]string{"server": address}, nil)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, session.Shutdown()) }()
	done := false
	received := 0
	for n := uint64(1); ; n++ {
		if ctx.Err() != nil {
			return ctx.Err()
		}
		if !done {
			r, ok := w.Drive(n)
			if !ok || r.Failed {
				return fmt.Errorf("player attempt %d failed: %+v", n, r)
			}
			if r.Progress != 0 {
				if r.Value != uint32(1-received) {
					return fmt.Errorf("player reply %d = %d", received, r.Value)
				}
				received++
			}
			done = r.Done
		}
		if done {
			if received != 2 {
				return fmt.Errorf("player received %d replies", received)
			}
			if err := session.Settle(); err != iox.ErrWouldBlock {
				return err
			}
		}
		if err := session.Poll(); err != nil && err != iox.ErrWouldBlock {
			return err
		}
		runtime.Gosched()
	}
}

func poll(t *testing.T, s Session) {
	t.Helper()
	if err := s.Poll(); err != nil && err != iox.ErrWouldBlock {
		t.Fatal(err)
	}
	runtime.Gosched()
}

func TestExchange(t *testing.T) {
	for _, generated := range []bool{true, false} {
		t.Run(map[bool]string{true: "generated", false: "direct"}[generated], func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
			defer cancel()
			client := make(chan error, 1)
			s, w, err := OpenObserved(ctx, map[string]string{"player": "listen://127.0.0.1:0"}, func(address string) error {
				go func() { client <- servePlayer(ctx, address) }()
				return nil
			}, 64)
			if err != nil {
				t.Fatal(err)
			}
			defer func() {
				if err := s.Shutdown(); err != nil {
					t.Error(err)
				}
			}()
			h := s.h
			var ref direct
			var n uint64
			step := func() Report {
				t.Helper()
				n++
				var r Report
				var ok bool
				if generated {
					r, ok = w.Drive(n)
				} else {
					r, ok = ref.step(h)
				}
				if !ok || r.Failed || ctx.Err() != nil {
					t.Fatalf("attempt %d: %+v, fault=%v, context=%v", n, r, h.fault, ctx.Err())
				}
				return r
			}

			// Fill the only slot. A refusal must leave generation one available.
			d, err := h.wire.Borrow(h.peers[0], width)
			if err != nil {
				t.Fatal(err)
			}
			q := custody.Request{Token: 1, Generation: 1}
			if r := step(); !r.Blocked || h.requests.Issued(q) || h.accepted != 0 || len(h.issued) != 0 {
				t.Fatalf("pressure changed custody: %+v", r)
			}
			if err := d.Abort(); err != nil {
				t.Fatal(err)
			}
			base := h.policy.Stats().ReleasedBlocks
			first := step()
			if first.Blocked || h.accepted != 1 || !h.requests.Issued(q) {
				t.Fatalf("retry: %+v", first)
			}
			old := h.out.receipt
			if generated {
				stale := w
				w, err = s.Replace(w)
				if err != nil {
					t.Fatal(err)
				}
				if _, ok := stale.Drive(n + 1); ok {
					t.Fatal("stale worker advanced")
				}
				if replay, ok := w.Drive(n); !ok || replay != first || h.out.receipt != old || h.accepted != 1 {
					t.Fatal("replaying an admission sent twice")
				}
			}
			var replies []byte
			for {
				r := step()
				if r.Progress != 0 {
					replies = append(replies, byte(r.Value))
				}
				if r.Done {
					break
				}
				if r.Blocked {
					poll(t, s)
				}
			}
			stats := h.policy.Stats()
			if !bytes.Equal(replies, []byte{1, 0}) || h.accepted != 2 || len(h.issued) != 2 ||
				!h.requests.Issued(q) || !h.requests.Issued(custody.Request{Token: 1, Generation: 2}) ||
				stats.Overflow || stats.ReleasedBlocks-base != 2*blocks || stats.Used.Receipts != 0 {
				t.Fatalf("replies=%v accepted=%d returned=%d used=%+v", replies, h.accepted, stats.ReleasedBlocks-base, stats.Used)
			}
			if _, ok := old.Observe(); ok {
				t.Fatal("slot reuse revived a returned receipt")
			}
			if generated {
				if err := s.Settle(); err != nil {
					t.Fatal(err)
				}
			}
			if err := <-client; err != nil {
				t.Fatal(err)
			}
		})
	}
}

// Withhold dispatch after the peer has read every byte. The final
// completion still owns the last range, even after an explicit stop.
func TestLateTarget(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	var peer net.Conn
	s, w, err := OpenObserved(ctx, map[string]string{"player": "listen://127.0.0.1:0"}, func(address string) error {
		var e error
		peer, e = net.DialTimeout("tcp4", address, time.Second)
		return e
	}, 64)
	if err != nil {
		t.Fatal(err)
	}
	defer peer.Close()
	defer func() {
		if err := s.Shutdown(); err != nil {
			t.Error(err)
		}
	}()
	h := s.h
	base := h.policy.Stats()
	if r, ok := w.Drive(1); !ok || r.Failed || r.Blocked {
		t.Fatalf("admission: %+v", r)
	}
	alias := h.out.receipt
	var header []byte
	count := uint64(blocks - 1)
	if os.Getenv("KOTO_TRANSPORT") == "framed" {
		header = []byte{254, 32, 1}
		count++
	}
	for h.policy.Stats().TargetsSettled < base.TargetsSettled+count {
		if ctx.Err() != nil {
			t.Fatal(ctx.Err())
		}
		poll(t, s)
	}
	if _, err := h.runtime.Ring().WaitExtended(nil); err != nil {
		t.Fatal(err)
	}
	if err := peer.SetReadDeadline(time.Now().Add(3 * time.Second)); err != nil {
		t.Fatal(err)
	}
	data := make([]byte, len(header)+width)
	if _, err := io.ReadFull(peer, data); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(data, append(header, bytes.Repeat([]byte{1}, width)...)) {
		t.Fatal("wire contents differ")
	}
	if err := h.wire.Abort(h.peers[0]); err != nil {
		t.Fatal(err)
	}
	state, ok := alias.Observe()
	stats := h.policy.Stats()
	if !ok || !state.Done || state.Released || state.Written != 8192 || state.Err != urex.ErrClosed ||
		h.settle() != iox.ErrWouldBlock || stats.ReleasedBlocks != base.ReleasedBlocks || stats.Used.Receipts != 1 {
		t.Fatalf("early settlement: %+v, used=%+v", state, stats.Used)
	}
	for !state.Released {
		if ctx.Err() != nil {
			t.Fatal(ctx.Err())
		}
		poll(t, s)
		state, ok = alias.Observe()
		if !ok {
			t.Fatal("lost retained receipt")
		}
	}
	var events [64]urex.Observation
	n, stats := s.Observe(events[:])
	// The connection can retire its input blocks in the same poll. The
	// output reservation still charges the full record until Return.
	returned := blocks + base.Used.Blocks - (stats.Used.Blocks - blocks)
	var observed uint64
	for _, e := range events[:n] {
		if e.Kind == urex.ReleaseObservation {
			observed += e.Count
		}
	}
	if state.Written != width || stats.Overflow || stats.Dropped != 0 || observed != uint64(returned) ||
		stats.ReleasedBlocks != base.ReleasedBlocks+observed || stats.Used.Receipts != 1 || stats.Used.Records != 1 {
		t.Fatalf("physical release: %+v, stats=%+v, events=%+v", state, stats, events[:n])
	}
	if err := h.settle(); err != urex.ErrClosed {
		t.Fatalf("lost stop result: %v", err)
	}
	if used := h.policy.Stats().Used; used.Records != 0 || used.Receipts != 0 {
		t.Fatalf("receipt charge retained: %+v", used)
	}
}
