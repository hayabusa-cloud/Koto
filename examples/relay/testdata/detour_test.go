// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package relay

import "testing"

// Ada sends a mark to Cy and a pair to Bo. Bo forwards the preceding
// pair before reading the next one. The host inspects a second queue
// only for Ada's ambiguous send while Cy is away.
func TestDetour(t *testing.T) {
	var ada Lead
	var bo Partner
	var cy Finish
	step := [...]func(*Host) (uint64, bool, error){ada.Step, bo.Step, cy.Step}
	direct, via, echo := route(1), route(1), route(1)
	word := [...][]*lane{{direct, via, via}, {echo, echo, via, via}, {direct, echo, echo}}
	var counts [3]int
	free := spares(2)
	checks, allowed := 0, 0
	commit := func(i int, paused bool) bool {
		phase := counts[i] % len(word[i])
		q := word[i][phase]
		send := i == 0 || i == 1 && phase < 2
		d := q.depth()
		if !free.ready(send, d) {
			return false
		}
		if paused {
			if i == 2 || i == 1 && phase == 0 && d == 2 {
				return false
			}
			if i == 0 && phase == 0 && d == 1 {
				checks++
				if via.depth() != 0 {
					return false
				}
				allowed++
			}
		}
		free = free.transfer(t, step[i], q, send)
		if !send {
			seen := q.history.Observe().Right
			// Bo's echo trails Ada's pair by one round.
			want := []bool{true, false}
			switch q {
			case via:
				want = []bool{true, false, false, true}
			case echo:
				want = []bool{false, true, true, false}
			}
			if seen.last != want[(seen.bits-1)%len(want)] {
				t.Fatalf("wrong bit for actor %d at %d", i, counts[i])
			}
		}
		counts[i]++
		return true
	}

	const cycles = 300
	for range cycles {
		// Always try Ada first. Sending greedily would strand Bo.
		for k := range 9 {
			if !commit(0, true) && !commit(1, true) {
				t.Fatalf("stopped after %d commits", k)
			}
		}
		if commit(0, true) || commit(1, true) || commit(2, true) {
			t.Fatal("exceeded the nine-commit horizon")
		}
		// Resume the same machines and drain two rounds in FIFO order.
		for _, i := range [...]int{2, 2, 2, 0, 1, 1, 1, 1, 2, 2, 2} {
			if !commit(i, false) {
				t.Fatalf("stalled while resuming actor %d", i)
			}
		}
		if free != 2 || direct.depth()+via.depth()+echo.depth() != 0 {
			t.Fatal("incomplete round")
		}
	}
	if checks <= allowed || allowed != cycles {
		t.Fatalf("checks=%d allowed=%d", checks, allowed)
	}
	t.Logf("committed=%v pauses=%d extra checks=%d allowed=%d", counts, cycles, checks, allowed)
}
