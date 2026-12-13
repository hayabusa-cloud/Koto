// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"testing"

	"code.hybscloud.com/koto/examples/lobby/wire"
)

// Mode indices agree with the site order in OrderTables.
const (
	bitMode = iota
	fourMode
	residueMode
)

// A path lists the successive destinations before any read, after
// the optional slot five and after table one.
type switchPath [3][]int

func circuit(start int) (path switchPath) {
	// Traverse every directed edge, then take two more changes
	// so each starting mode reads the next vote in a different mode.
	for cut := range path {
		a, b, c := start, (start+1)%3, (start+2)%3
		path[cut] = []int{b, c, a, c, b, a, b, c}
		start = c
	}
	return path
}

// Each edge has one entry per old state, including both verdicts.
// A marked edge appends one alternate target for its ambiguous state.
type transfers [3][3][]byte

func (edges *transfers) check(t *testing.T, late bool) {
	t.Helper()
	// In mode order (bit, four states, residue), the two price
	// schedules move one permission from the first edge to the next.
	want := [3][3]int{{0, 5, 5}, {6, 0, 6}, {6, 6, 0}}
	if late {
		want[0][1], want[1][2] = 4, 7
	}
	for from, targets := range edges {
		for to, row := range targets {
			if len(row) != want[from][to] {
				t.Fatalf("late=%t: %d → %d has %d entries, want %d", late, from, to, len(row), want[from][to])
			}
		}
	}
}

func (edges *transfers) transfer(from, to, cut int, old attendance[[3]byte]) byte {
	row := edges[from][to]
	width := len(old.next) + 2
	// Only residue one can need the signal on a modular exit.
	// For the other two observers, only state zero can need it.
	index := int(old.state)
	if len(row) > width && old.state == reportBit(from == residueMode) && cut == 2 {
		index = width
	}
	return row[index]
}

func (edges *transfers) replay(t *testing.T, p participant, route []wire.StreamPeer,
	plans [3]network, initial int, path switchPath, five int, c *orderCodes, change *transferCode, want bool) {
	t.Helper()
	next := [3][][3]byte{c.Bit.Next[:], change.Unmarked.Next[:], c.ExtraState.Next[:]}
	labels := [3]*[6][2]byte{&c.Bit.Labels, &change.Unmarked.Labels, &c.ExtraState.Labels}
	mode := initial
	observer := attendance[[3]byte]{next: next[mode]}
	check := func() {
		if got := observer.Observe(); got.known && got.start != want {
			t.Fatalf("path %d → %v, observer %d after %d commits: got %+v, want %t",
				initial, path, mode, p.port.Committed(), got, want)
		}
	}
	receive := func(end int) {
		for p.port.Committed() < end {
			table, yes := committedVote(t, p, p.port.Committed(), 6)
			observer = observer.Step(labels[mode][table][reportBit(yes)])
			check()
		}
	}
	for cut, end := range [...]int{0, five, five + 1} {
		receive(end)
		for _, to := range path[cut] {
			before := observer.Observe()
			redirectReads(t, route, plans[to].Roles[0].Peers, end)
			observer = attendance[[3]byte]{next: next[to], state: edges.transfer(mode, to, cut, observer)}
			if before.known && observer.Observe() != before {
				t.Fatalf("switch %d → %d at cut %d reopened a verdict", mode, to, cut)
			}
			mode = to
			check()
		}
	}
	receive(len(route) / 2)
	if !observer.Observe().known {
		t.Fatalf("observer %d did not decide after all votes", mode)
	}
}
