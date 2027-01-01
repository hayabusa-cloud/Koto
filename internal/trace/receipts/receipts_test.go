// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package receipts_test

import (
	"fmt"
	"slices"
	"testing"

	"code.hybscloud.com/koto/internal/trace/receipts"
)

func send(i uint32) receipts.Event       { return receipts.Event{Send: &i} }
func retire(xs ...uint32) receipts.Event { return receipts.Event{Retire: xs} }

// Replay every hidden choice of a live occurrence. A world is the set of
// sends that can still arrive together, encoded by their event positions.
func worlds(events []receipts.Event) []int {
	states := []int{0}
	for i, e := range events {
		if e.Send != nil {
			for j := range states {
				states[j] |= 1 << i
			}
			continue
		}
		var next []int
		for _, live := range states {
			for k, s := range events[:i] {
				if live&(1<<k) != 0 && slices.Contains(e.Retire, *s.Send) {
					next = append(next, live&^(1<<k))
				}
			}
		}
		states = next
	}
	return states
}

func check(t *testing.T, classes int, events []receipts.Event) {
	states := worlds(events)
	got, pairs, err := receipts.Derive(classes, events)
	if len(states) == 0 {
		if err == nil {
			t.Fatalf("accepted impossible history %v", events)
		}
		return
	}
	if err != nil {
		t.Fatalf("history %v: %v", events, err)
	}
	var possible, sends, reports int
	for _, live := range states {
		possible |= live
	}
	for i, e := range events {
		if e.Send != nil {
			sends |= 1 << i
		} else {
			reports |= 1 << i
		}
	}
	// Replay the supplied pairs once, in witness order. Class agreement
	// alone could mask a wrong occurrence when the same reply was sent twice.
	for _, p := range pairs {
		if reports&(1<<p.Report) == 0 || sends&(1<<p.Send) == 0 || p.Send >= p.Report ||
			!slices.Contains(events[p.Report].Retire, *events[p.Send].Send) {
			t.Fatalf("bad assignment %v for %v", pairs, events)
		}
		sends &^= 1 << p.Send
		reports &^= 1 << p.Report
	}
	for _, p := range pairs {
		for j, s := range events[:p.Report] {
			if sends&(1<<j) != 0 && slices.Contains(events[p.Report].Retire, *s.Send) {
				sends |= 1 << p.Send
				break
			}
		}
	}
	if reports != 0 || sends != possible {
		t.Fatalf("history %v witness %v: missing reports %b, survivors %b, want %b", events, pairs, reports, sends, possible)
	}
	var want []int
	for i := range classes {
		for j, e := range events {
			if possible&(1<<j) != 0 && int(*e.Send) == i {
				want = append(want, i)
				break
			}
		}
	}
	if !slices.Equal(got, want) {
		t.Fatalf("history %v: got %v, want %v", events, got, want)
	}
}

func TestAllHistories(t *testing.T) {
	alphabet := []receipts.Event{send(0), send(1), retire(0), retire(1), retire(0, 1)}
	var visit func([]receipts.Event)
	visit = func(h []receipts.Event) {
		check(t, 2, h)
		if len(h) < 7 {
			for _, e := range alphabet {
				visit(append(h, e))
			}
		}
	}
	visit(nil)
}

func TestReassignment(t *testing.T) {
	for _, h := range [][]receipts.Event{
		// The first report can move to class 1. Class 2 arrived too late.
		{send(0), send(1), retire(0, 2, 1), send(2), retire(0)},
		// Two narrow reports each need a different reassignment.
		{send(0), send(1), send(0), send(2), retire(0, 1), retire(0, 2), retire(0), retire(0)},
		{send(0), send(1), send(2), send(3), retire(0, 1), retire(1, 2), retire(2, 3)},
		{send(0), send(1), send(2), send(3), retire(0, 1), retire(1, 2), retire(2, 3), retire(0)},
		{send(1), retire(1, 1), send(1), send(1), retire(1)},
		{send(1), retire(1, 1), retire(1)},
		{send(1), {Retire: []uint32{}}},
	} {
		check(t, 4, h)
	}
}

func TestDeriveFreeSend(t *testing.T) {
	// Each report can take a free send without moving the first pair.
	// The second send has the same class. The third has a different one.
	h := []receipts.Event{send(0), send(0), send(1), retire(0), retire(0, 1), retire(0, 1)}
	pending, pairs, err := receipts.Derive(2, h)
	want := []receipts.Match{{Report: 3, Send: 0}, {Report: 4, Send: 1}, {Report: 5, Send: 2}}
	if err != nil || len(pending) != 0 || !slices.Equal(pairs, want) {
		t.Fatalf("survivors %v, witness %v, error %v", pending, pairs, err)
	}
}

func TestDeriveEarlierReport(t *testing.T) {
	// The same survivors have two different witnesses. When report 2
	// takes send 1, free send 3 reaches send 0 through report 4. Only
	// then can report 2 free send 1, since it predates send 3.
	for _, tc := range []struct {
		first receipts.Event
		want  []receipts.Match
	}{
		{retire(0, 1), []receipts.Match{{Report: 2, Send: 0}, {Report: 4, Send: 3}}},
		{retire(1, 0), []receipts.Match{{Report: 4, Send: 0}, {Report: 2, Send: 1}}},
	} {
		h := []receipts.Event{send(0), send(1), tc.first, send(0), retire(0)}
		pending, pairs, err := receipts.Derive(2, h)
		if err != nil || !slices.Equal(pending, []int{0, 1}) || !slices.Equal(pairs, tc.want) {
			t.Fatalf("first %v: survivors %v, witness %v, error %v", tc.first.Retire, pending, pairs, err)
		}
	}
}

func BenchmarkDerive(b *testing.B) {
	for _, n := range []int{64, 512} {
		// All but one reply have been acknowledged. Each receipt
		// can spend any of the sends from either class.
		b.Run(fmt.Sprintf("shared/%d", n), func(b *testing.B) {
			var events []receipts.Event
			for i := range n {
				events = append(events, send(uint32(i%2)))
			}
			for range n - 1 {
				events = append(events, retire(0, 1))
			}
			benchmarkHistory(b, 2, events)
		})
		b.Run(fmt.Sprintf("distinct/%d", n), func(b *testing.B) {
			var events []receipts.Event
			for i := range uint32(n) {
				events = append(events, send(i), retire(i))
			}
			benchmarkHistory(b, n, events)
		})
		// Only the last class is free. The final report needs the
		// first class, so every earlier report has to move one step.
		b.Run(fmt.Sprintf("chain/%d", n), func(b *testing.B) {
			var events []receipts.Event
			for i := range uint32(n) {
				events = append(events, send(i))
			}
			for i := range uint32(n - 1) {
				events = append(events, retire(i, i+1))
			}
			benchmarkHistory(b, n, append(events, retire(0)))
		})
	}
}

func BenchmarkDeriveSparse(b *testing.B) {
	// Only one class in 64 appears in the history.
	var events []receipts.Event
	for i := range uint32(64) {
		events = append(events, send(i*64), retire(i*64))
	}
	benchmarkHistory(b, 4096, events)
}

func benchmarkHistory(b *testing.B, classes int, events []receipts.Event) {
	b.ReportAllocs()
	for b.Loop() {
		if _, _, err := receipts.Derive(classes, events); err != nil {
			b.Fatal(err)
		}
	}
}
