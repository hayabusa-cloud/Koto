// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package award

import (
	"bufio"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/urex"
)

func TestRegroup(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 90*time.Second)
	defer cancel()
	client := exec.CommandContext(ctx, "node", "regroup.mjs", os.Getenv("PROVIDER"), os.Getenv("PIN"))
	client.Dir = ".."
	client.Stderr = os.Stderr
	in, err := client.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	out, err := client.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := client.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if client.ProcessState == nil {
			cancel()
			client.Wait()
		}
	}()
	reader := bufio.NewReader(out)
	var north, south string
	if _, err := fmt.Fscanln(reader, &north, &south); err != nil {
		t.Fatal(err)
	}
	confirm := func(phase string, rank uint32) {
		t.Helper()
		var stage string
		var value uint32
		if _, err := fmt.Fscanln(reader, &stage, &value); err != nil || stage != phase || value != rank {
			t.Fatal("expected", phase, rank, "received", stage, value, err)
		}
	}
	s, w, err := Open(ctx, map[string]string{"north": north, "south": south}, nil)
	if err != nil {
		t.Fatal(err)
	}
	h := s.h
	defer func() {
		if h.current != nil {
			s.Shutdown()
		}
	}()
	pump := func() {
		t.Helper()
		if err := ctx.Err(); err != nil {
			t.Fatal(err)
		}
		if err := s.Poll(); err != nil && err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
	}
	proof := fmt.Sprintf("def livePeers : Lane × Lane := (%s,%s)\n", urex.KotoLane(h.peers[1]), urex.KotoLane(h.peers[2]))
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
			urex.KotoStored(h.original[i].receipt, false, i, h.last[i+1].rank)
		}
		if pc == 3 {
			proof += fmt.Sprintf("def heard : Nat × Nat := (%d,%d)\n", h.cursor.data[0], h.cursor.data[1])
			// Flush the first payload, then withhold completion dispatch
			// until the client has switched and forwarded the queued award.
			loan := h.original[0].receipt
			for !urex.KotoPayloadLoan(loan) {
				pump()
			}
			if k, err := h.runtime.Ring().WaitExtended(nil); k != 0 || err != nil {
				t.Fatal(k, err)
			}
			confirm("queued", h.last[1].rank)
			verify := h.runtime.KotoHandoff()
			old := w
			w, err = s.Replace(old)
			if err != nil {
				t.Fatal(err)
			}
			if _, ok := old.Drive(n); ok {
				t.Fatal("revoked grant remained usable")
			}
			if got, ok := w.Drive(n); !ok || got != r {
				t.Fatal("failed to recover the first send", got)
			}
			if _, err := fmt.Fprintln(in, "switch"); err != nil {
				t.Fatal(err)
			}
			confirm("partial", h.last[1].rank)
			if !urex.KotoPayloadLoan(loan) || !errors.Is(loan.Return(), iox.ErrWouldBlock) {
				t.Fatal("north loan became returnable after eight deliveries")
			}
			if _, err := fmt.Fprintln(in, "continue"); err != nil {
				t.Fatal(err)
			}
			if err := in.Close(); err != nil {
				t.Fatal(err)
			}
			confirm("switched", h.last[1].rank)
			verify(h.runtime)
			if !urex.KotoPayloadLoan(loan) || !errors.Is(loan.Return(), iox.ErrWouldBlock) {
				t.Fatal("north loan disappeared before completion dispatch")
			}
		}
		if r.Done {
			proof += fmt.Sprintf("def tableResult : Nat := %d\n", r.Value)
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
	if err = s.Shutdown(); err != nil {
		t.Fatal(err)
	}
	if stats := h.policy.Stats(); stats.Used != (urex.Resources{}) || stats.Residents != 0 {
		t.Fatal(stats)
	}
	confirm("done", 1)
	if err := client.Wait(); err != nil {
		t.Fatal(err)
	}
	proof += urex.KotoTrace("live")
	if err := os.WriteFile("live.events", []byte(proof), 0600); err != nil {
		t.Fatal(err)
	}
	t.Log("64 players, 62 relays, routes changed after three bids and eight deliveries, two settled awards")
}
