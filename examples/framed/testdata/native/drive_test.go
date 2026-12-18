// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"encoding/binary"
	"errors"
	"io"
	"net"
	"os"
	"os/exec"
	"strconv"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/urex"
)

// Each worker is a separate process. Only its poll number and the public
// result travel over this test connection. The supervisor selects the grant.
func TestControllerProcess(t *testing.T) {
	address := os.Getenv("KOTO_CONTROL")
	if address == "" {
		t.Skip("run by TestInterruptedPoll")
	}
	n, err := strconv.ParseUint(os.Getenv("KOTO_FIRST"), 10, 64)
	if err != nil {
		t.Fatal(err)
	}
	c, err := net.DialTimeout("tcp4", address, 5*time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	if err := c.SetDeadline(time.Now().Add(12 * time.Second)); err != nil {
		t.Fatal(err)
	}
	for {
		if err := binary.Write(c, binary.BigEndian, n); err != nil {
			t.Fatal(err)
		}
		var r pollReport
		if err := binary.Read(c, binary.BigEndian, &r); err != nil {
			t.Fatal(err)
		}
		if r.Number != n || r.Failed {
			t.Fatal(r)
		}
		if r.Done {
			if r.Value != 1 || r.Blocked {
				t.Fatal(r)
			}
			return
		}
		n++
	}
}

type controller struct {
	cmd  *exec.Cmd
	link *net.TCPConn
}

func connect(t *testing.T, n uint64) controller {
	t.Helper()
	l, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	if err := l.SetDeadline(time.Now().Add(10 * time.Second)); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestControllerProcess$")
	cmd.Env = append(os.Environ(), "KOTO_CONTROL="+l.Addr().String(), "KOTO_FIRST="+strconv.FormatUint(n, 10))
	cmd.Stderr = os.Stderr
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if cmd.ProcessState == nil {
			cmd.Process.Kill()
			cmd.Wait()
		}
	})
	c, err := l.AcceptTCP()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	if err := c.SetDeadline(time.Now().Add(12 * time.Second)); err != nil {
		t.Fatal(err)
	}
	return controller{cmd, c}
}

func (c controller) ask(t *testing.T) uint64 {
	t.Helper()
	var n uint64
	if err := binary.Read(c.link, binary.BigEndian, &n); err != nil {
		t.Fatal(err)
	}
	return n
}

func (c controller) reply(t *testing.T, r pollReport) {
	t.Helper()
	if err := binary.Write(c.link, binary.BigEndian, r); err != nil {
		t.Fatal(err)
	}
}

func TestInterruptedPoll(t *testing.T) {
	for _, after := range []bool{false, true} {
		name := "before"
		if after {
			name = "after"
		}
		t.Run(name, func(t *testing.T) {
			bids, deliver := players(t)
			h, clients := table(t)
			old := h.current
			if _, ok := old.drive(2); ok {
				t.Fatal("gap")
			}
			// The first request is blocked. Its replay must stay blocked
			// after the input arrives. Only the next ordinal may read it.
			first, ok := old.drive(1)
			if !ok || !first.Blocked {
				t.Fatal(first)
			}
			for i, c := range clients {
				write(t, c, wire(bids[i]))
			}
			poll := func() {
				if err := h.runtime.Poll(); err != nil && err != iox.ErrWouldBlock {
					t.Fatal(err)
				}
			}
			conn := connect(t, 1)
			poll()
			var n uint64
			for {
				n = conn.ask(t)
				if h.cursor.position == 3 {
					break
				}
				r, ok := old.drive(n)
				if !ok || r.Failed || n == 1 && r != first {
					t.Fatal(n, r)
				}
				conn.reply(t, r)
				poll()
			}
			var saved pollReport
			if after {
				saved, ok = old.drive(n)
				if !ok || saved.Blocked || saved.Failed || h.cursor.position != 4 {
					t.Fatal(saved)
				}
				// Lose both the accepted payload and the worker's report.
				// The owner must retain this receipt across reconnection.
				dropFirst(t, h, clients[0], wire(bids[0]))
			}
			// Interrupt the request on either side of TrySend. Do not
			// dispatch a completion before the successor recovers it.
			if err := conn.cmd.Process.Kill(); err != nil {
				t.Fatal(err)
			}
			if err := conn.cmd.Wait(); err == nil {
				t.Fatal("worker was not interrupted")
			}
			var extra [1]byte
			if _, err := conn.link.Read(extra[:]); !errors.Is(err, io.EOF) {
				t.Fatalf("worker still connected: %v", err)
			}
			if _, err := old.move(nil); err != urex.ErrClosed || h.current != old {
				t.Fatal("granted without an owner")
			}
			if _, err := old.move(new(owner)); err != urex.ErrClosed {
				t.Fatal("wrong owner")
			}
			conn = connect(t, n)
			request := conn.ask(t)
			if request != n {
				t.Fatal(request, n)
			}
			next, err := old.move(h)
			if err != nil {
				t.Fatal(err)
			}
			if _, ok := old.drive(n); ok {
				t.Fatal("stale grant")
			}
			r, ok := next.drive(request)
			if !ok || r.Failed || r.Blocked || after && r != saved {
				t.Fatal(r)
			}
			if h.cursor.position != 4 || h.policy.Stats().Used.Receipts != 1 {
				t.Fatal("wrong admission count")
			}
			original := h.original[0].receipt
			if state, ok := original.Observe(); !ok || state.Released {
				t.Fatal("lost loan", state)
			}
			var replacement urex.Receipt
			if after {
				if err := next.lost(1, 0); err != nil {
					t.Fatal(err)
				}
				replacement = h.retry[0].receipt
				if replacement == original || h.policy.Stats().Used.Receipts != 2 {
					t.Fatal("replacement needs a separate receipt")
				}
				if replay, ok := next.drive(n); !ok || replay != saved {
					t.Fatal("data retry changed the poll report")
				}
				if err := next.lost(1, 0); err != urex.ErrInvalidParam {
					t.Fatal("duplicated the replacement", err)
				}
			}
			if _, ok := next.drive(n - 1); ok {
				t.Fatal("expired poll")
			}
			for {
				conn.reply(t, r)
				if r.Done {
					break
				}
				poll()
				r, ok = next.drive(conn.ask(t))
				if !ok || r.Failed {
					t.Fatal(r)
				}
			}
			if err := conn.cmd.Wait(); err != nil {
				t.Fatal(err)
			}
			if replay, ok := next.drive(r.Number); !ok || replay != r {
				t.Fatal(replay)
			}
			if _, ok := next.drive(r.Number + 1); ok {
				t.Fatal("terminal poll repeated")
			}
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
				msg := receive(t, c, wire(bids[0]))
				deliver(i+1, binary.BigEndian.Uint32(msg[len(msg)-width:]))
			}
			if _, ok := original.Observe(); ok {
				t.Fatal("original still live")
			}
			if after {
				if _, ok := replacement.Observe(); ok {
					t.Fatal("replacement still live")
				}
			}
			if h.policy.Stats().Used.Receipts != 0 {
				t.Fatal("outstanding receipt")
			}
		})
	}
}

func TestTerminalReport(t *testing.T) {
	h, clients := table(t)
	w := h.current
	write(t, clients[0], wire(3))
	for n := uint64(1); ; n++ {
		r, ok := w.drive(n)
		if !ok {
			t.Fatal("unexpected refusal")
		}
		if r.Failed {
			if replay, ok := w.drive(n); !ok || replay != r {
				t.Fatal(replay)
			}
			if _, ok := w.drive(n + 1); ok {
				t.Fatal("polled after failure")
			}
			break
		}
		if !r.Blocked {
			t.Fatal(r)
		}
		if err := h.runtime.Poll(); err != nil && err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
	}
}
