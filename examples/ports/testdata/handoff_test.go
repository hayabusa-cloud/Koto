// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"encoding/json"
	"io"
	"os"
	"testing"

	"code.hybscloud.com/koto/examples/lobby/handoff"
	score "code.hybscloud.com/koto/examples/lobby/score"
	"code.hybscloud.com/tempo"
)

// One checked population and a fresh stream per pair of workers. The
// receiver never sees the sender's labels or either player's input.
type codebook struct {
	Ports [2]score.Port
	Send  []struct {
		Stored [2]byte
		Symbol byte
	}
	Receive []struct {
		Known, Target [2]byte
		Symbol        byte
	}
}

func (b *codebook) encode(stored [2]byte) (byte, bool) {
	for _, row := range b.Send {
		if row.Stored == stored {
			return row.Symbol, true
		}
	}
	return 0, false
}

func (b *codebook) decode(known [2]byte, symbol byte) ([2]byte, bool) {
	for _, row := range b.Receive {
		if row.Known == known && row.Symbol == symbol {
			return row.Target, true
		}
	}
	return [2]byte{}, false
}

func (b *codebook) capture(pair [2][1]uint32) (stored, known [2]byte, ok bool) {
	for i, turn := range pair {
		r, hit := b.Ports[i].Capture(turn[0])
		if !hit {
			return stored, known, false
		}
		stored[i], known[i] = r.Stored, r.Known
	}
	return stored, known, true
}

func readHandoff(t *testing.T, name string, dst any) {
	t.Helper()
	raw, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(raw, dst); err != nil {
		t.Fatal(err)
	}
}

func TestHandoff(t *testing.T) {
	var spec struct{ Turns [][2][1]uint32 }
	var result struct{ Plan codebook }
	readHandoff(t, "handoff.json", &spec)
	readHandoff(t, "handoff-result.json", &result)
	b := &result.Plan
	if len(spec.Turns) != 6 || len(b.Send) != 3 || len(b.Receive) != 6 {
		t.Fatal("wrong joint population or codebook")
	}
	if _, ok := b.Ports[1].Capture(1); ok {
		t.Fatal("accepted an unlisted local turn")
	}
	if _, ok := b.decode([2]byte{}, 0xff); ok {
		t.Fatal("accepted an unknown symbol")
	}
	for _, transport := range []string{"pipe", "tcp", "sess"} {
		t.Run(transport, func(t *testing.T) {
			tx, rx, err := streams(t.Context(), transport)
			if err != nil {
				t.Fatal(err)
			}
			defer tx.Close()
			defer rx.Close()
			for i, pair := range spec.Turns {
				stored, known, ok := b.capture(pair)
				if !ok {
					t.Fatal("missing local report", i)
				}
				msg, ok := b.encode(stored)
				if !ok || msg >= 3 {
					t.Fatal("missing sender row", stored)
				}
				wrote := sendBytes(tx, []byte{msg})
				var wire [1]byte
				if _, err := io.ReadFull(rx, wire[:]); err != nil {
					t.Fatal(err)
				}
				if err := <-wrote; err != nil {
					t.Fatal(err)
				}
				target, ok := b.decode(known, wire[0])
				if !ok || target != [2]byte{byte(pair[0][0]), 0} {
					t.Fatal("wrong prediction", i, target)
				}
			}
		})
	}
	// Only the local computation is measured. Both peers already
	// have the tables, and the transport supplies one intact symbol.
	if n := testing.AllocsPerRun(100, func() {
		for _, pair := range spec.Turns {
			stored, known, saved := b.capture(pair)
			msg, sent := b.encode(stored)
			target, ok := b.decode(known, msg)
			if !saved || !sent || !ok || target[0] != byte(pair[0][0]) {
				t.Fatal("wrong local result")
			}
		}
	}); n != 0 {
		t.Fatalf("local handoff allocated %g times", n)
	}
}

// Independent reference for the construction in Delayed.lean. It models
// both rules as fresh turns and renames whole columns to match the wire.
func (b *codebook) retainOld(t *testing.T) {
	t.Helper()
	for old := range byte(2) {
		r, hit := b.Ports[1].Capture(2 + 2*uint32(old))
		current, ok := b.encode([2]byte{0, r.Stored})
		if !hit || !ok || current < old {
			t.Fatal("missing or conflicting old name", old)
		}
		swap := func(symbol byte) byte {
			switch symbol {
			case current:
				return old
			case old:
				return current
			}
			return symbol
		}
		for i := range b.Send {
			b.Send[i].Symbol = swap(b.Send[i].Symbol)
		}
		for i := range b.Receive {
			b.Receive[i].Symbol = swap(b.Receive[i].Symbol)
		}
	}
}

func TestHandoffInFlight(t *testing.T) {
	// Check the established column permutation independently of the
	// actual decoder installed below.
	var reference struct{ Plan codebook }
	readHandoff(t, "overlap2-result.json", &reference)
	reference.Plan.retainOld(t)
	old, first, err := streams(t.Context(), "tcp")
	if err != nil {
		t.Fatal(err)
	}
	defer old.Close()
	defer first.Close()
	next, second, err := streams(t.Context(), "sess")
	if err != nil {
		t.Fatal(err)
	}
	defer next.Close()
	defer second.Close()

	// Old names are independent of the new table. Queue both before
	// installation and defer reading them until a new reply has arrived.
	if err := <-sendBytes(old, []byte{0, 1}); err != nil {
		t.Fatal(err)
	}
	var result struct{ Plan codebook }
	// Each receipt leaves one old reply with an unknown receiver move.
	readHandoff(t, "live-result.json", &result)
	b := &result.Plan
	if len(b.Send) != 2 || len(b.Receive) != 8 {
		t.Fatal("expected two fresh choices and four symbols for each receiver move")
	}
	// The new worker starts at the cut. The test also keeps the
	// original worker's observer for comparison on the same receipts.
	var original handoff.Monitor
	for i := range 2 {
		original = original.Step(handoff.Send(2 * i)).Step(handoff.Send(2*i + 1)).Step(handoff.Retire(i))
	}
	switched, ok := original.Extend()
	if !ok || switched != handoff.ExtendedAtCut() {
		t.Fatal("cannot recover the precise observer with two old replies in flight")
	}
	observer := tempo.Both(switched, handoff.AtCut())
	checkOld := func(first int) {
		t.Helper()
		pair := observer.Observe()
		if pair.Left != pair.Right || !pair.Left.Covered() || pair.Left.Remaining != uint64(2-first) {
			t.Fatal("workers disagree", pair)
		}
		for i := range 4 {
			if pair.Left.MayArrive(i) != (i >= 2*first) {
				t.Fatal("wrong old reply", i, pair)
			}
		}
	}
	checkOld(0)
	check := func(src io.Reader, selection byte, fresh bool) {
		t.Helper()
		var wire [1]byte
		if _, err := io.ReadFull(src, wire[:]); err != nil {
			t.Fatal(err)
		}
		// The decoder receives only the move and symbol. Exercise each
		// receiver move separately with the same delivered symbol.
		for move := range byte(2) {
			r, hit := b.Ports[0].Capture(2 + 2*uint32(move))
			known := [2]byte{r.Known, 0}
			answer, ok := b.decode(known, wire[0])
			if !fresh {
				if prior, found := reference.Plan.decode(known, wire[0]); !found || prior != answer {
					t.Fatal("delayed answer differs from the restored table", move, wire[0])
				}
			}
			ready := selection
			if fresh && move == 0 {
				ready ^= 1
			}
			if !hit || !ok || answer != [2]byte{2*move + ready, 0} {
				t.Fatalf("move %d, symbol %d, fresh %v, got %v", move, wire[0], fresh, answer)
			}
		}
	}
	for choice := range byte(2) {
		r, hit := b.Ports[1].Capture(3 + 2*uint32(choice))
		msg, ok := b.encode([2]byte{0, r.Stored})
		if !hit || !ok || msg < 2 || msg >= 4 {
			t.Fatal("new name collides with pending symbols", msg)
		}
		wrote := sendBytes(next, []byte{msg})
		check(second, choice, true)
		if err := <-wrote; err != nil {
			t.Fatal(err)
		}
		check(first, choice, false)
		// One old number has now been consumed on this stream. The fresh
		// reply above belongs to the new sender, outside the old catalog.
		// The receiver supplies the move for this delivery. The wire byte
		// alone still identifies only the pair. Exercise both moves.
		move := int(choice)
		precise, broad := observer.Parts()
		precise = precise.Step(handoff.Retire(2 + 2*int(choice) + move))
		broad = broad.Step(handoff.Retire(int(choice)))
		observer = tempo.Both(precise, broad)
		checkOld(int(choice) + 1)
	}
}

func TestHandoffBatch(t *testing.T) {
	m := handoff.Monitor{}.StepN(handoff.Send(0), 64).Step(handoff.Send(2))
	if m.StepN(handoff.Retire(0), 65).Observe().Status != handoff.Impossible {
		t.Fatal("the first pair cannot retire a reply from the second")
	}
	m = m.StepN(handoff.Retire(0), 64)
	if o := m.Observe(); o.Status != handoff.OK || o.Remaining != 1 || o.MayArrive(0) || !o.MayArrive(2) {
		t.Fatal("expected one reply from class 2", o)
	}
	next, ok := m.Extend()
	if !ok || next != (handoff.Extended{}).Step(handoff.Send(2)) {
		t.Fatal("the new worker lost the remaining reply")
	}
	if next.Step(handoff.Retire(4)) != (handoff.Extended{}) {
		t.Fatal("a precise receipt for class 2 should settle the last reply")
	}
}
