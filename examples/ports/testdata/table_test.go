// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package ports

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"
	"unsafe"

	"code.hybscloud.com/koto/custody"
)

func TestCourt(t *testing.T) {
	for i := range uint32(7) {
		h := &Table{event: i, visible: true}
		var court Court
		_, _, _, err := court.Step(h)
		if err != nil {
			t.Fatal(err)
		}
		h.player, _ = h.cell.Acquire(1, 42)
		_, _ = h.Delegate()
		expect := []uint32{0, 0, 0, 1, 1, 2, 2}[i]
		for k := range 4 {
			_, v, done, err := court.Step(h)
			if err != nil || done != (k == 3) || done && (v != expect || h.reply != expect) {
				t.Fatal(i, k, v, h.reply, err)
			}
		}
	}
	h := &Table{event: 7, visible: true}
	var court Court
	for range 2 {
		if _, _, done, err := court.Step(h); done || err == nil {
			t.Fatal("spare code was accepted or retried")
		}
		// A valid later input cannot repair an already consumed invalid answer.
		h.event, h.visible = 1, true
	}
}

// The direct baseline runs the same host methods in the same order. No
// instrumentation or protocol metadata lives in either polling machine.
type directCourt struct{ pc, event uint32 }

func (c *directCourt) Step(h *Table) (uint64, uint32, bool, error) {
	selected := uint32(0)
	if c.event > 0 {
		selected = (c.event - 1) / 2
	}
	var n uint64
	var err error
	switch c.pc {
	case 0:
		var input uint32
		input, n, err = h.ReadTurn()
		if err == nil {
			c.event = input
		}
	case 1:
		n, err = h.Accept()
	case 2:
		n, err = h.Reply(selected)
	case 3:
		n, err = h.Close()
	case 4:
		n, err = h.Release()
	case 5:
		return 0, selected, true, nil
	}
	if err == nil {
		c.pc++
		if c.pc == 5 {
			return n, selected, true, nil
		}
	}
	return n, 0, false, err
}

func TestDirectCourt(t *testing.T) {
	if unsafe.Sizeof(Court{}) != unsafe.Sizeof(directCourt{}) {
		t.Fatal("extra state in generated machine")
	}
	for rank := range uint32(7) {
		var generated Court
		var direct directCourt
		var x, y Table
		for attempt := range 8 {
			for _, h := range []*Table{&x, &y} {
				switch attempt {
				case 1:
					h.event, h.visible = rank, true
				case 3:
					h.player, _ = h.cell.Acquire(1, rank)
					if _, err := h.Delegate(); err != nil {
						t.Fatal(err)
					}
				}
			}
			n, v, done, err := generated.Step(&x)
			m, w, over, fault := direct.Step(&y)
			if n != m || v != w || done != over || err != fault || x.reply != y.reply || x.ready != y.ready || x.visible != y.visible || done != (attempt >= 6) {
				t.Fatalf("different outcome at rank %d, poll %d", rank, attempt)
			}
		}
	}
}

// Move at every boundary, including after the receive has populated the
// result register. Keep the old ticket to check immediate revocation.
func TestEveryCut(t *testing.T) {
	for cut := 0; cut <= 5; cut++ {
		h := new(Table)
		w := custody.Start[Player](h)
		for position := 0; position <= 5; position++ {
			if position == cut {
				old := w
				var ok bool
				w, ok = old.Move(h)
				if !ok {
					t.Fatalf("move at %d", cut)
				}
				if _, _, _, err := old.Step(); err != custody.ErrWorker {
					t.Fatalf("stale ticket at %d", cut)
				}
			}
			if position == 2 && !h.loan.Settle() {
				t.Fatal("missing loan")
			}
			if position == 3 {
				h.ready, h.reply = true, 2
			}
			_, v, done, err := w.Step()
			if err != nil || done != (position >= 4) || done && v != 2 {
				t.Fatal(cut, position, v, done, err)
			}
		}
		c, ok := h.offer.Accept(2)
		if !ok {
			t.Fatal("missing transfer")
		}
		if v, ok := c.Release(); !ok || v != 6 {
			t.Fatal("missing frame")
		}
	}
}

func TestPendingLoan(t *testing.T) {
	h := new(Table)
	a := custody.Start[Player](h)
	for range 2 {
		if _, _, _, err := a.Step(); err != nil {
			t.Fatal(err)
		}
	}
	next, ok := a.Move(h)
	if !ok {
		t.Fatal("move refused")
	}
	if n := testing.AllocsPerRun(1000, func() {
		if _, _, done, err := next.Step(); done || err != pending {
			t.Fatal("lost loan")
		}
	}); n != 0 {
		t.Fatalf("pending allocations %v", n)
	}
}

// Record the observable host calls outside the generated machines. The
// multiplayer checker consumes the same two logs, without this interleaving.
func TestMove(t *testing.T) {
	h := new(Table)
	a := custody.Start[Player](h)
	b := custody.Start[Court](h)
	// Each channel has one fixed address for this round.
	type route struct {
		peer     string
		exchange int
	}
	var local route
	transfer := route{"court", 1}
	type event = map[string]any
	var player, court []event
	check := func(log *[]event, worker int, op string, r route, poll func() (uint64, uint32, bool, error), want error, last bool) {
		t.Helper()
		n, v, done, err := poll()
		if err != want || done != last || last && v != 2 {
			t.Fatalf("value=%d done=%v error=%v", v, done, err)
		}
		e := event{"kind": "poll", "op": op, "worker": worker, "progress": n, "control": "ok"}
		if r.peer != "" {
			e["peer"], e["exchange"] = r.peer, r.exchange
		}
		switch {
		case err == pending:
			e["control"] = "wouldBlock"
		case op == "send" && r.peer == "court":
			*log = append(*log, event{"kind": "admit", "token": 7, "generation": 1})
			e["ticket"], e["value"] = 1, h.event
		case op == "send":
			e["ticket"], e["value"] = 1, h.reply
		case op == "recv" && r.peer == "player":
			e["value"] = h.event
		case op == "recv":
			e["value"] = h.reply
		case op != "close":
			e["ticket"] = 1
		}
		*log = append(*log, e)
	}
	check(&player, 0, "acquire", local, a.Step, nil, false)
	check(&player, 0, "send", route{"court", 0}, a.Step, nil, false)
	check(&court, 0, "recv", route{"player", 0}, b.Step, nil, false)
	if h.event != 6 {
		t.Fatal(h.event)
	}
	check(&player, 0, "delegate", transfer, a.Step, pending, false)
	check(&court, 0, "accept", route{"player", 1}, b.Step, pending, false)
	if _, ok := a.Move(new(Table)); ok {
		t.Fatal("orphaned the loan")
	}
	retired := a
	a, ok := retired.Move(h)
	if !ok {
		t.Fatal("move refused")
	}
	player = append(player, event{"kind": "move", "worker": 0, "owner": 0})
	if _, _, _, err := retired.Step(); err != custody.ErrWorker {
		t.Fatal("stale ticket")
	}
	check(&player, 1, "delegate", transfer, a.Step, pending, false)
	if !h.loan.Settle() {
		t.Fatal("settlement")
	}
	player = append(player, event{"kind": "cqe", "token": 7, "generation": 1, "more": false})
	check(&player, 1, "delegate", transfer, a.Step, nil, false)
	check(&court, 0, "accept", route{"player", 1}, b.Step, nil, false)
	b, ok = b.Move(h)
	if !ok {
		t.Fatal("court move")
	}
	court = append(court, event{"kind": "move", "worker": 0, "owner": 0})
	check(&court, 1, "send", route{"player", 2}, b.Step, nil, false)
	check(&player, 1, "recv", route{"court", 2}, a.Step, nil, false)
	check(&player, 1, "close", local, a.Step, nil, true)
	check(&court, 1, "close", local, b.Step, nil, false)
	check(&court, 1, "release", local, b.Step, nil, true)
	if _, ok := h.cell.Acquire(1, 0); !ok {
		t.Fatal("resource leak")
	}
	raw, err := os.ReadFile("calls.json")
	if err != nil {
		t.Fatal(err)
	}
	var input struct{ Roles []struct{ Events []event } }
	if err := json.Unmarshal(raw, &input); err != nil {
		t.Fatal(err)
	}
	for i, log := range [][]event{player, court} {
		got, err := json.Marshal(log)
		if err != nil {
			t.Fatal(err)
		}
		want, err := json.Marshal(input.Roles[i].Events)
		if err != nil || !bytes.Equal(got, want) {
			t.Fatalf("role %d reported different host calls: %s", i, got)
		}
	}
}
