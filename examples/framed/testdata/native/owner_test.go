// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bufio"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"maps"
	"net"
	"os"
	"os/exec"
	"testing"
	"time"
	"unsafe"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/urex"
)

// All three processes run compiler output, with addresses passed by name.
func TestThreeCommands(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	var args []string
	for _, name := range []string{"south", "north"} {
		cmd := exec.CommandContext(ctx, "./"+name+"/play", "table", "listen://127.0.0.1:0")
		cmd.Stderr = os.Stderr
		out, err := cmd.StdoutPipe()
		if err != nil {
			t.Fatal(err)
		}
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		from := bufio.NewReader(out)
		var address string
		if _, err := fmt.Fscanln(from, &address); err != nil {
			t.Fatal(name, err)
		}
		args = append(args, name, address)
		defer func() {
			var rank int
			if _, err := fmt.Fscanln(from, &rank); err != nil || rank != 1 {
				t.Error(name, rank, err)
			}
			if err := cmd.Wait(); err != nil {
				t.Error(name, err)
			}
		}()
	}
	result, err := exec.CommandContext(ctx, "./table", args...).CombinedOutput()
	if err != nil || string(result) != "1\n" {
		t.Fatalf("table: %q %v", result, err)
	}
}

func table(t *testing.T) (*owner, [2]*net.TCPConn) {
	t.Helper()
	var ls [2]*net.TCPListener
	addresses := map[string]string{}
	for i, name := range []string{"north", "south"} {
		l, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer l.Close()
		ls[i], addresses[name] = l, l.Addr().String()
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	t.Cleanup(cancel)
	h, err := open(ctx, addresses)
	if err != nil {
		t.Fatal(err)
	}
	var peers [2]*net.TCPConn
	t.Cleanup(func() {
		if err := h.shutdown(); err != nil {
			t.Error(err)
		}
		for _, c := range peers {
			if c != nil {
				c.Close()
			}
		}
		if s := h.policy.Stats(); s.Used != (urex.Resources{}) || s.Residents != 0 {
			t.Error("custody at exit", s)
		}
	})
	for i, l := range ls {
		until := time.Now().Add(10 * time.Second)
		if err := l.SetDeadline(until); err != nil {
			t.Fatal(err)
		}
		c, err := l.AcceptTCP()
		if err != nil {
			t.Fatal(err)
		}
		peers[i] = c
		if err := c.SetDeadline(until); err != nil {
			t.Fatal(err)
		}
	}
	return h, peers
}

func wire(v uint32) []byte {
	data := binary.BigEndian.AppendUint32(nil, v)
	if os.Getenv("PROVIDER") == "framed" {
		return append([]byte{4}, data...)
	}
	return data
}

func write(t *testing.T, c *net.TCPConn, data []byte) {
	t.Helper()
	if n, err := c.Write(data); err != nil || n != len(data) {
		t.Fatal(n, err)
	}
}

func receive(t *testing.T, c *net.TCPConn, want []byte) []byte {
	t.Helper()
	b := make([]byte, len(want))
	if _, err := io.ReadFull(c, b); err != nil || string(b) != string(want) {
		t.Fatal(b, want, err)
	}
	return b
}

func pump(t *testing.T, h *owner, until func() bool) {
	t.Helper()
	deadline := time.Now().Add(5 * time.Second)
	for !until() {
		if time.Now().After(deadline) {
			t.Fatal("no owner progress")
		}
		if err := h.runtime.Poll(); err != nil && err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
		if h.fault != nil {
			t.Fatal(h.fault)
		}
	}
}

// Compare the same seven actions, owner and physical cut with direct Go.
type direct struct {
	pc   uint32
	bids [2]uint32
}

func (d *direct) step(h *owner) (n uint64, v uint32, done bool, err error) {
	v = d.bids[0]
	if v == 0 {
		v = d.bids[1]
	}
	switch d.pc {
	case 0, 1:
		var bid uint32
		bid, n, err = h.read(int(d.pc) + 1)
		if err == nil {
			if bid >= 3 {
				d.pc = ^uint32(0)
				return n, 0, false, machineInvalid{}
			}
			d.bids[d.pc] = bid
		}
	case 2:
		n, err = h.borrow(1, 0)
	case 3:
		n, err = h.send(1, 0, v)
	case 4:
		n, err = h.send(2, 1, v)
	case 5:
		n, err = h.end()
	case 6:
		n, err = h.release(0)
	case 7:
		return 0, v, true, nil
	default:
		return 0, 0, false, machineInvalid{}
	}
	if err == nil {
		d.pc++
	}
	if d.pc == 7 {
		return n, v, true, nil
	}
	return n, 0, false, err
}

// The relay can discard a physical copy without delivering it to either
// generated client. Commit only the two ranks observed after the handoff.
func players(t *testing.T) ([2]uint32, func(int, uint32)) {
	t.Helper()
	cmd := exec.Command("node", "clients.mjs")
	cmd.Stderr = os.Stderr
	in, err := cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		in.Close()
		if err := cmd.Wait(); err != nil {
			t.Error(err)
		}
	})
	from := bufio.NewReader(out)
	next := func() uint32 {
		var v uint32
		if _, err := fmt.Fscanln(from, &v); err != nil {
			t.Fatal(err)
		}
		return v
	}
	return [2]uint32{next(), next()}, func(seat int, rank uint32) {
		if _, err := fmt.Fprintf(in, "%d %d\n%d 0\n", seat, rank, seat); err != nil {
			t.Fatal(err)
		}
		if next() != 3 || next() != rank {
			t.Fatal("client disagreed", seat, rank)
		}
	}
}

func dropFirst(t *testing.T, h *owner, c *net.TCPConn, first []byte) {
	t.Helper()
	// Submit the payload without dispatching its completion. A
	// framed header has its own target before that payload.
	for i := range len(first) - width + 1 {
		if err := h.runtime.Poll(); err != nil && err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
		ring := h.runtime.Ring()
		if n, err := ring.WaitExtended(nil); n != 0 || err != nil {
			t.Fatal(n, err)
		}
		if i < len(first)-width {
			receive(t, c, first[:1])
			until := time.Now().Add(5 * time.Second)
			for ring.CQPending() == 0 {
				if time.Now().After(until) {
					t.Fatal("missing header completion")
				}
				if _, err := ring.WaitExtended(nil); err != nil {
					t.Fatal(err)
				}
			}
		}
	}
	receive(t, c, first[len(first)-width:]) // lost before client delivery
}

func TestLoss(t *testing.T) {
	if unsafe.Sizeof(machine{}) != unsafe.Sizeof(direct{}) {
		t.Fatal("extra machine storage")
	}
	for _, mode := range []string{"generated", "direct"} {
		t.Run(mode, func(t *testing.T) {
			bids, deliver := players(t)
			h, clients := table(t)
			var d direct
			pc := &h.cursor.position
			poll := func() (uint64, uint32, bool, error) { return h.current.step() }
			if mode == "direct" {
				pc = &d.pc
				poll = func() (uint64, uint32, bool, error) { return d.step(h) }
			}
			// Count dispatches by the address actually polled. The kernel
			// can require different numbers of retries on separate runs.
			var attempts [7]int
			step := func() (uint64, uint32, bool, error) {
				before := *pc
				attempts[before]++
				n, v, done, err := poll()
				want := before
				if err == nil {
					want++
				}
				if *pc != want {
					t.Fatalf("poll %d moved to %d, want %d", before, *pc, want)
				}
				return n, v, done, err
			}
			commit := func(done bool) {
				t.Helper()
				pump(t, h, func() bool {
					_, v, end, err := step()
					if err == iox.ErrWouldBlock {
						return false
					}
					if err != nil || end != done || done && v != 1 {
						t.Fatal(v, end, err)
					}
					return true
				})
			}
			// The second peer arrives first. A partial first rank cannot
			// advance the cursor or be replaced by the other peer's bid.
			write(t, clients[1], wire(bids[1]))
			first := wire(bids[0])
			write(t, clients[0], first[:len(first)-1])
			for range 3 {
				if err := h.runtime.Poll(); err != nil && err != iox.ErrWouldBlock {
					t.Fatal(err)
				}
				if _, _, _, err := step(); err != iox.ErrWouldBlock {
					t.Fatal("partial input committed", err)
				}
			}
			write(t, clients[0], first[len(first)-1:])
			for range 4 {
				commit(false)
			}
			receipt := h.original[0].receipt
			dropFirst(t, h, clients[0], first)
			if r, ok := receipt.Observe(); !ok || r.Released {
				t.Fatal("lost custody", r)
			}
			old := h.current
			if _, err := old.move(new(owner)); !errors.Is(err, urex.ErrClosed) {
				t.Fatal("orphaned loan")
			}
			w, err := old.move(h)
			if err != nil {
				t.Fatal(err)
			}
			if _, _, _, err := old.step(); err != urex.ErrClosed {
				t.Fatal("old worker resumed")
			}
			if err := w.lost(2, 0); err == nil {
				t.Fatal("wrong peer retried")
			}
			if err := w.lost(1, 0); err != nil {
				t.Fatal(err)
			}
			if err := w.lost(1, 0); err == nil {
				t.Fatal("duplicate retry")
			}
			commit(false)
			commit(false)
			if s := h.policy.Stats().Used; s.Receipts != 3 || s.Records-s.Waiters != 3 {
				t.Fatal("unsettled copies", s)
			}
			// Hold the event loop still. Each probe sees the very same
			// pending receipt. Exclude allocation probes from the workload.
			if *pc != 6 || len(h.issued) != 3 {
				t.Fatal("wrong release cut", *pc, len(h.issued))
			}
			issued := maps.Clone(h.issued)
			// Compare the two Step methods on this owner. The probes copy
			// only the position and ranks. The original worker commits.
			in := h.cursor.data
			if mode == "direct" {
				in = d.bids
			}
			m := machine{position: *pc, data: in}
			ref := direct{pc: *pc, bids: in}
			measure := func(probe func(*owner) (uint64, uint32, bool, error)) float64 {
				return testing.AllocsPerRun(100, func() {
					if n, v, done, err := probe(h); err != iox.ErrWouldBlock || n != 0 || v != 0 || done {
						t.Fatal("early release", n, v, done, err)
					}
				})
			}
			generated, handwritten := measure(m.Step), measure(ref.step)
			if m.position != *pc || ref.pc != *pc || m.data != in || ref.bids != in {
				t.Fatal("probe changed the release cut")
			}
			if generated != 0 || handwritten != 0 {
				t.Fatal("pending release allocated", generated, handwritten)
			}
			commit(true)
			pump(t, h, func() bool {
				err := h.settle()
				if err == iox.ErrWouldBlock {
					return false
				}
				if err != nil {
					t.Fatal(err)
				}
				return true
			})
			for i, c := range clients {
				msg := receive(t, c, first)
				deliver(i+1, binary.BigEndian.Uint32(msg[len(msg)-width:]))
			}
			if _, ok := receipt.Observe(); ok {
				t.Fatal("receipt survived release")
			}
			if s := h.policy.Stats().Used; s.Receipts != 0 || s.Records != s.Waiters {
				t.Fatal("leak", s)
			}
			if !maps.Equal(h.issued, issued) {
				t.Fatal("lost issued keys after settlement", len(h.issued))
			}
			t.Logf("%d-byte machine, %d issued keys, two deliveries, blocked release allocations generated=%g direct=%g",
				unsafe.Sizeof(machine{}), len(h.issued), generated, handwritten)
			t.Logf("dispatches by operation [north south borrow sendNorth sendSouth close release] = %v", attempts)
		})
	}
}

// Realize every subset of retries, including simultaneous occupancy of
// both banks. A worker change cannot substitute one receipt for another.
func TestReceiptInventory(t *testing.T) {
	for mask := range 1 << sends {
		t.Run(fmt.Sprintf("retry-%02b", mask), func(t *testing.T) {
			h, peers := table(t)
			for i, c := range peers {
				write(t, c, wire(uint32(i+1)))
			}
			step := func(done bool) {
				pump(t, h, func() bool {
					_, v, end, err := h.current.step()
					if err == iox.ErrWouldBlock {
						return false
					}
					if err != nil || end != done || done && v != 1 {
						t.Fatal(v, end, err)
					}
					return true
				})
			}
			for range 3 {
				step(false) // both inputs and the first borrow
			}
			live := make(map[urex.Receipt]*output)
			save := func(o *output) {
				if _, ok := o.receipt.Observe(); !ok || live[o.receipt] != nil {
					t.Fatal("absent or duplicate receipt")
				}
				live[o.receipt] = o
			}
			for i := range sends {
				step(false)
				save(&h.original[i])
				if _, err := h.current.move(h); err != nil {
					t.Fatal(err)
				}
				if mask&(1<<i) != 0 {
					if err := h.current.lost(i+1, i); err != nil {
						t.Fatal(err)
					}
					save(&h.retry[i])
				}
			}
			admitted := len(live)
			check := func() {
				t.Helper()
				if len(h.issued) != admitted {
					t.Fatalf("owner remembers %d of %d identities", len(h.issued), admitted)
				}
				for r, slot := range live {
					if _, ok := r.Observe(); !ok || r != slot.receipt {
						t.Fatal("receipt moved or returned early")
					}
				}
				if s := h.policy.Stats().Used; int(s.Receipts) != len(live) {
					t.Fatal("receipt charge", s, len(live))
				}
			}
			step(false) // half-close
			check()
			first := h.original[0].receipt
			step(true) // only the named buffer
			delete(live, first)
			if _, ok := first.Observe(); ok {
				t.Fatal("named receipt still observable")
			}
			check()
			pump(t, h, func() bool {
				err := h.settle()
				if err == iox.ErrWouldBlock {
					return false
				}
				if err != nil {
					t.Fatal(err)
				}
				return true
			})
			for r, slot := range live {
				if _, ok := r.Observe(); ok || slot.receipt != (urex.Receipt{}) {
					t.Fatal("stale receipt survived final drain")
				}
			}
			clear(live)
			check()
			for i := range sends {
				if !h.original[i].sent || h.retry[i].sent != (mask&(1<<i) != 0) {
					t.Fatal("lost publication history after drain")
				}
				if _, err := h.send(i+1, i, 1); err != urex.ErrInvalidParam {
					t.Fatalf("replayed instruction %d: %v", i, err)
				}
			}
			for id := range h.issued {
				// The provider is closed. A replay must be refused before
				// TrySend, even when presented at another output address.
				candidate := output{sealed: id}
				if err := h.publish(1, &candidate, publication{}); err != urex.ErrInvalidParam || candidate.sealed != id {
					t.Fatalf("replayed record after drain: %v", err)
				}
			}
			check()
			for i, c := range peers {
				receive(t, c, wire(1))
				if mask&(1<<i) != 0 {
					receive(t, c, wire(1))
				}
			}
		})
	}
}

func TestStopWithAcceptedReceipt(t *testing.T) {
	h, peers := table(t)
	for i, c := range peers {
		write(t, c, wire(uint32(i+1)))
	}
	for range 4 {
		pump(t, h, func() bool {
			_, _, _, err := h.current.step()
			if err == iox.ErrWouldBlock {
				return false
			}
			if err != nil {
				t.Fatal(err)
			}
			return true
		})
	}
	receipt := h.original[0].receipt
	if _, ok := receipt.Observe(); !ok {
		t.Fatal("missing receipt")
	}
	if err := h.shutdown(); !errors.Is(err, urex.ErrClosed) {
		t.Fatal("expected an interrupted send", err)
	}
	if _, ok := receipt.Observe(); ok {
		t.Fatal("receipt survived shutdown")
	}
}

func TestRank(t *testing.T) {
	for _, mode := range []string{"generated", "direct"} {
		t.Run(mode, func(t *testing.T) {
			h, peers := table(t)
			step := h.current.step
			if mode == "direct" {
				var d direct
				step = func() (uint64, uint32, bool, error) { return d.step(h) }
			}
			write(t, peers[0], wire(3))
			pump(t, h, func() bool {
				_, _, _, err := step()
				if err == iox.ErrWouldBlock {
					return false
				}
				if _, ok := err.(machineInvalid); !ok {
					t.Fatal(err)
				}
				return true
			})
			if _, _, _, err := step(); err == nil || err == iox.ErrWouldBlock {
				t.Fatal("continued after invalid rank")
			}
			if h.policy.Stats().Used.Receipts != 0 {
				t.Fatal("invalid rank produced an output")
			}
		})
	}
}
