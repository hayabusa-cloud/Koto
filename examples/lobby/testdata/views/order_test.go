// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"slices"
	"testing"

	"code.hybscloud.com/koto/examples/lobby/wire"
)

// The labels are indexed at the port. Each observer receives only a
// letter. Neither its table nor its initial state depends on the roster.
type orderCodes struct {
	Bit struct {
		Labels [6][2]byte
		Next   [2][3]byte
	}
	ExtraLetter struct {
		Labels [6][2]byte
		Next   [2][4]byte
	}
	ExtraState struct {
		Labels [6][2]byte
		Next   [3][3]byte
	}
}

func (c *orderCodes) follow(t *testing.T, p participant, tables int, constrained, want bool) {
	t.Helper()
	bit := attendance[[3]byte]{next: c.Bit.Next[:]}
	wide := attendance[[4]byte]{next: c.ExtraLetter.Next[:]}
	tall := attendance[[3]byte]{next: c.ExtraState.Next[:]}
	check := func(i int, verdict roundVerdict) {
		if verdict.known && verdict.start != want || i+1 == tables && !verdict.known {
			t.Fatalf("after receive %d of %d: verdict %+v, want %t", i+1, tables, verdict, want)
		}
	}
	for i := range tables {
		table, vote := committedVote(t, p, i, 6)
		v := reportBit(vote)
		if constrained {
			wide = wide.Step(c.ExtraLetter.Labels[table][v])
			tall = tall.Step(c.ExtraState.Labels[table][v])
			check(i, wide.Observe())
			check(i, tall.Observe())
		} else {
			bit = bit.Step(c.Bit.Labels[table][v])
			check(i, bit.Observe())
		}
	}
}

// The visibility of a cut is separate from the number of commits.
// After a missing table five, the first two cuts have identical logs.
type transferCode struct {
	Markers  [3]bool
	Resume   [2][4]byte
	Carry    [4]byte
	Unmarked struct {
		Labels [6][2]byte
		Next   [4][3]byte
	}
}

// Permute only unread receive slots. An in-flight byte stays in its
// original FIFO. No send slot, stream or controller is replaced.
func redirectReads(t *testing.T, route []wire.StreamPeer, target []string, spent int) {
	t.Helper()
	n := len(route) / 2
	for i := spent; i < n; i++ {
		j := slices.IndexFunc(route[i:n], func(p wire.StreamPeer) bool { return p.Name == target[i] })
		if j < 0 {
			t.Fatalf("missing future receive from %s", target[i])
		}
		route[i], route[i+j] = route[i+j], route[i]
	}
	if !slices.EqualFunc(route, target, func(p wire.StreamPeer, name string) bool { return p.Name == name }) {
		t.Fatal("target disagrees with committed route or replies")
	}
}

func (c *orderCodes) changeOrder(t *testing.T, p participant, route []wire.StreamPeer, target []string,
	spent int, change *transferCode, marker bool, want bool) {
	t.Helper()
	bit := attendance[[3]byte]{next: c.Bit.Next[:]}
	tall := attendance[[3]byte]{next: c.ExtraState.Next[:]}
	for i := range spent {
		table, yes := committedVote(t, p, i, 6)
		v := reportBit(yes)
		bit = bit.Step(c.Bit.Labels[table][v])
		tall = tall.Step(c.ExtraState.Labels[table][v])
	}
	redirectReads(t, route, target, p.port.Committed())
	// Each alternative sees only its own letters. Only the small to
	// three-state transfer uses a row selected by the cut marker.
	wide := attendance[[4]byte]{next: c.ExtraLetter.Next[:], state: bit.state}
	marked := attendance[[3]byte]{next: c.ExtraState.Next[:], state: change.Resume[reportBit(marker)][bit.state]}
	plain := attendance[[3]byte]{next: change.Unmarked.Next[:], state: change.Carry[bit.state]}
	if prior := bit.Observe(); prior.known && (wide.Observe() != prior || marked.Observe() != prior || plain.Observe() != prior) {
		t.Fatalf("reopened verdict at commit %d", spent)
	}
	n := len(route) / 2
	for i := spent; i < n; i++ {
		table, yes := committedVote(t, p, i, 6)
		v := reportBit(yes)
		wide = wide.Step(c.ExtraLetter.Labels[table][v])
		tall = tall.Step(c.ExtraState.Labels[table][v])
		marked = marked.Step(c.ExtraState.Labels[table][v])
		plain = plain.Step(change.Unmarked.Labels[table][v])
		for _, got := range [...]roundVerdict{wide.Observe(), tall.Observe(), marked.Observe(), plain.Observe()} {
			if got.known && got.start != want || i+1 == n && !got.known {
				t.Fatalf("switch after %d, receive %d of %d: verdict %+v, want %t", spent, i+1, n, got, want)
			}
		}
	}
}

func TestReceiveOrder(t *testing.T) {
	var codes orderCodes
	if err := readJSON("order-code.json", &codes); err != nil {
		t.Fatal(err)
	}
	var change transferCode
	if err := readJSON("order-transfer.json", &change); err != nil {
		t.Fatal(err)
	}
	var profiles [2]transfers
	if err := readJSON("order-repeat.json", &profiles); err != nil {
		t.Fatal(err)
	}
	for i := range profiles {
		profiles[i].check(t, i == 1)
	}
	load := func(name string, tables int) network {
		base := "order-" + name
		return linkedBallot(t, base+".json", base+"-link.json", tables)
	}
	ref := load("original-56", 6)
	var rooms [3][4]network
	for i, order := range []string{"planned", "constrained", "shifted"} {
		for guests, suffix := range []string{"0", "5", "6", "56"} {
			rooms[i][guests] = load(order+"-"+suffix, [4]int{4, 5, 5, 6}[guests])
		}
	}

	tours := [...]switchPath{circuit(bitMode), circuit(fourMode), circuit(residueMode)}
	const lineups = 1 << 12
	var messages, returns int
	for mask := range lineups {
		want := mask == lineups-1
		full := playRoster(t, ref, mask, want, func(context.Context, map[string]participant) {})
		// Two away players remove their entire optional table. A single
		// ready player keeps the table and produces a negative vote.
		guests := 0
		if mask>>8&3 != 0 {
			guests |= 1
		}
		if mask>>10&3 != 0 {
			guests |= 2
		}
		compare := func(played map[string]result) {
			for name, got := range played {
				before := full[name]
				if name != "referee" && (before.value != got.value || !slices.Equal(before.frames, got.frames)) {
					t.Fatalf("mask %012b changed %s from %+v to %+v", mask, name, before, got)
				}
				returns++
				for _, frame := range got.frames {
					if frame.Sent {
						messages++
					}
				}
			}
		}
		planned, constrained, shifted := rooms[0][guests], rooms[1][guests], rooms[2][guests]
		for i, n := range [...]network{planned, constrained} {
			compare(playRoster(t, n, mask, want, func(_ context.Context, room map[string]participant) {
				codes.follow(t, room["referee"], (len(room)-1)/3, i == 1, full["referee"].value)
			}))
		}
		// The three boundaries are before any slot, after optional five
		// and after required one. The owner knows the roster.
		five := guests & 1
		for cut, spent := range [...]int{0, five, five + 1} {
			compare(playRouted(t, planned, mask, want, func(_ context.Context, room map[string]participant, route []wire.StreamPeer) {
				codes.changeOrder(t, room["referee"], route, shifted.Roles[0].Peers, spent, &change, change.Markers[cut], want)
			}))
		}
		plans := [3]network{planned, shifted, shifted}
		for i := range profiles {
			run := func(from int, path switchPath) {
				compare(playRouted(t, plans[from], mask, want, func(_ context.Context, room map[string]participant, route []wire.StreamPeer) {
					profiles[i].replay(t, room["referee"], route, plans, from, path, five, &codes, &change, want)
				}))
			}
			for from, path := range tours {
				run(from, path)
			}
			// Finish immediately after the critical change. On a longer
			// path the next transfer can hide a wrong answer.
			switch mask {
			case 1<<10 - 1: // Only table six is absent.
				run(bitMode, switchPath{2: {residueMode}})
				run(bitMode, switchPath{2: {fourMode, residueMode}})
			case 1<<8 - 1: // Both optional tables are absent.
				run(residueMode, switchPath{2: {bitMode}})
				run(residueMode, switchPath{2: {fourMode}})
			}
		}
	}
	// Two fixed plans, three single changes and two price schedules
	// with three starts each. Either guest table plays in 3/4 of rooms.
	const regular = (2 + 3 + 2*3) * lineups
	const rounds = regular + 8
	const tables = 4*regular + 2*(3*regular/4) + 4*5 + 4*4
	if messages != 6*tables || returns != rounds+3*tables {
		t.Fatalf("got %d messages and %d returns across the reordered rooms", messages, returns)
	}
	t.Logf("4096 reference rooms, 8192 fixed, 12288 single changes, 24576 circuits and 8 short paths, %d messages and %d returns in the reordered rooms", messages, returns)
}
