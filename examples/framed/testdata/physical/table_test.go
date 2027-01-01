// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package award

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/urex"
)

// Both peers see the same award. Only the connection and the receipt
// distinguish the two original messages and their replacement copies.
func TestOverlap(t *testing.T) {
	for _, name := range []string{"drain", "cancel", "mixed", "retryStop"} {
		t.Run(name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
			defer cancel()
			until, _ := ctx.Deadline()
			var listeners [2]*net.TCPListener
			addresses := make(map[string]string)
			for i, peer := range []string{"north", "south"} {
				l, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
				if err != nil {
					t.Fatal(err)
				}
				defer l.Close()
				listeners[i], addresses[peer] = l, l.Addr().String()
			}
			s, w, err := Open(ctx, addresses, nil)
			if err != nil {
				t.Fatal(err)
			}
			defer func() {
				if s.h.current != nil {
					s.Shutdown()
				}
			}()
			h := s.h
			proof := fmt.Sprintf("def %sPeers : Lane × Lane := (%s,%s)\n", name,
				urex.KotoLane(h.peers[1]), urex.KotoLane(h.peers[2]))
			word := func(rank uint32) []byte {
				var b []byte
				if _, framed := any(h.wire).(*urex.Framed); framed {
					b = append(b, width)
				}
				return binary.BigEndian.AppendUint32(b, rank)
			}
			var clients [2]*net.TCPConn
			for i, l := range listeners {
				if err := l.SetDeadline(until); err != nil {
					t.Fatal(err)
				}
				c, err := l.AcceptTCP()
				if err != nil {
					t.Fatal(err)
				}
				defer c.Close()
				clients[i] = c
				if err := c.SetDeadline(until); err != nil {
					t.Fatal(err)
				}
				if _, err := c.Write(word(uint32(i + 1))); err != nil {
					t.Fatal(err)
				}
			}
			pump := func() {
				t.Helper()
				if ctx.Err() != nil {
					t.Fatal(ctx.Err())
				}
				if err := s.Poll(); err != nil && err != iox.ErrWouldBlock {
					t.Fatal(err)
				}
			}
			wait := func(receipt urex.Receipt) {
				t.Helper()
				for {
					done, ok := receipt.Observe()
					if !ok || done.Err != nil {
						t.Fatal("north lost its receipt", done)
					}
					if done.Released {
						return
					}
					pump()
				}
			}
			for n := uint64(1); ; n++ {
				pc := h.cursor.position
				r, ok := w.Drive(n)
				if !ok || r.Failed {
					t.Fatal(r, h.fault)
				}
				if r.Blocked {
					pump()
					continue
				}
				if pc == 3 || pc == 4 {
					i := int(pc) - 3
					v := h.last[i+1].rank
					urex.KotoStored(h.original[i].receipt, false, i, v)
					if name == "retryStop" && i == 0 {
						// The first copy has arrived. Keep its receipt and
						// cancel the retry on this same connection.
						wait(h.original[i].receipt)
						want := word(v)
						got := make([]byte, len(want))
						if _, err := io.ReadFull(clients[i], got); err != nil || !bytes.Equal(got, want) {
							t.Fatal("missing original award", got, err)
						}
					}
					if err := w.Retry(uint32(i+2), uint32(i)); err != nil {
						t.Fatal(err)
					}
					urex.KotoStored(h.retry[i].receipt, true, i, h.last[i+1].rank)
					// Keep both north receipts after the provider finishes.
					// Stopping the south lane must not change their results.
					if name == "mixed" && i == 0 {
						wait(h.retry[i].receipt)
					}
				}
				if pc == 4 {
					// Submit all pending heads. Change workers before
					// dispatching their completions.
					pump()
					before := h.policy.Stats()
					if before.Residents != 2 || before.Used.Receipts != 4 {
						t.Fatal("expected four outstanding receipts", before)
					}
					verify := h.runtime.KotoHandoff()
					old := w
					w, err = s.Replace(old)
					if err != nil {
						t.Fatal(err)
					}
					if _, ok := old.Drive(n); ok {
						t.Fatal("retired worker advanced the table")
					}
					if got, ok := w.Drive(n); !ok || got != r || h.policy.Stats().Used != before.Used {
						t.Fatal("replayed poll changed the reservation inventory", got)
					}
					verify(h.runtime)
					if name != "drain" {
						break
					}
				}
				if r.Done {
					if r.Value != 1 {
						t.Fatal(r)
					}
					for err = s.Settle(); err == iox.ErrWouldBlock; err = s.Settle() {
						pump()
					}
					if err != nil {
						t.Fatal(err)
					}
					break
				}
			}
			err = s.Shutdown()
			if name != "drain" && !errors.Is(err, urex.ErrClosed) || name == "drain" && err != nil {
				t.Fatal(err)
			}
			if stats := h.policy.Stats(); stats.Used != (urex.Resources{}) || stats.Residents != 0 {
				t.Fatal("owner still holds resources", stats)
			}
			if name == "drain" || name == "mixed" {
				want := bytes.Repeat(word(1), 2)
				for i, c := range clients {
					if name == "mixed" && i == 1 {
						continue
					}
					got, err := io.ReadAll(c)
					if err != nil || !bytes.Equal(got, want) {
						t.Fatal("expected two copies of one award", got, err)
					}
				}
			}
			t.Log(len(urex.KotoEvents), "provider events")
			proof += urex.KotoTrace(name)
			if err := os.WriteFile(name+".events", []byte(proof), 0600); err != nil {
				t.Fatal(err)
			}
		})
	}
}
