// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package relay

import "testing"

// Clock gives both teams the next mark. Pair reports two marks to
// Board, Trio three. Board sometimes pauses before reading any of them.
func TestFinals(t *testing.T) {
	t.Run("six", func(t *testing.T) { playFinals(t, 6) })
	t.Run("seven", func(t *testing.T) { playFinals(t, 7) })
}

func playFinals(t *testing.T, slots int) {
	const (
		board = iota
		pair
		clock
		trio
	)
	var b Board
	var p Pair
	var c Clock
	var r Trio
	step := [...]func(*Host) (uint64, bool, error){b.Step, p.Step, c.Step, r.Step}
	two, three, toPair, toTrio := route(1), route(1), route(1), route(1)
	word := [...][]*lane{
		board: {three, two, three, three, two},
		pair:  {two, toPair, two},
		clock: {toTrio, toPair},
		trio:  {three, three, three, toTrio},
	}
	free := spares(slots - 4)
	var counts [4]int
	// Specialize the comparison to the next depth we already know.
	// With seven slots only Trio needs to inspect both other queues.
	allowed := func(i, phase, d int) bool {
		switch {
		case i == board:
			return false
		case i == pair && phase == 2 && d == 1:
			return false
		case i == pair && phase == 0 && d == 2:
			return slots == 7 && toTrio.depth() >= 2
		case i == clock && phase == 0 && d == 2:
			return slots == 6
		case i == clock && phase == 0 && d == 1:
			if slots == 6 {
				return two.depth() >= 2
			}
			return two.depth() >= 3
		case i == trio && phase == 1 && d == 1:
			if slots == 6 {
				return two.depth() < 2
			}
			return two.depth()+toTrio.depth() < 4
		}
		return true
	}
	commit := func(i int, guarded bool) bool {
		phase := counts[i] % len(word[i])
		q := word[i][phase]
		send := i == clock || i == pair && phase != 1 || i == trio && phase != 3
		d := q.depth()
		if !free.ready(send, d) || guarded && !allowed(i, phase, d) {
			return false
		}
		free = free.transfer(t, step[i], q, send)
		if i == board {
			want := [...]bool{false, false, true, false, true, true, true, false, true, false}
			if q.history.Observe().Right.last != want[counts[i]] {
				t.Fatalf("wrong mark at Board receipt %d", counts[i])
			}
		}
		counts[i]++
		return true
	}

	// The prefix runs without the replacement. After installation
	// every remaining move is forced, up to the end of the pause.
	type install struct{ prefix, forced []int }
	trioFirst := []int{trio, trio, trio, clock, clock}
	cuts := []install{
		{[]int{pair, clock, clock, pair, trio}, trioFirst},
		{[]int{pair, clock, clock, pair, trio, pair}, []int{clock, clock}},
	}
	if slots == 7 {
		cuts = []install{
			{[]int{pair, clock, clock, pair, pair, trio}, trioFirst},
			{[]int{pair, clock, clock, pair, pair, pair, trio}, []int{clock, clock, pair}},
			{[]int{pair, clock, clock, pair, pair, clock, clock, trio}, []int{pair, pair}},
		}
	}
	const cycles = 300
	for cycle := range cycles {
		counts = [4]int{}
		cut := cuts[cycle%len(cuts)]
		for _, i := range cut.prefix {
			if !commit(i, false) {
				t.Fatal("failed to prepare the pause", counts)
			}
		}
		for _, i := range cut.forced {
			for j := range step {
				if j != i && commit(j, true) {
					t.Fatalf("allowed %d before %d at %v", j, i, counts)
				}
			}
			if !commit(i, true) {
				t.Fatalf("refused %d at %v", i, counts)
			}
		}
		for j := range step {
			if commit(j, true) {
				t.Fatal("exceeded pause horizon", counts)
			}
		}
		// Resume without rebuilding endpoints. Complete exactly two turns.
		for {
			moved := false
			for j := range step {
				if counts[j] < 2*len(word[j]) && commit(j, false) {
					moved = true
					break
				}
			}
			if !moved {
				break
			}
		}
		if counts != [4]int{10, 6, 4, 8} || free != spares(slots-4) || two.depth()+three.depth()+toPair.depth()+toTrio.depth() != 0 {
			t.Fatal("incomplete turns", counts, free)
		}
	}
	t.Logf("pauses=%d board receipts=%d installation points=%d", cycles, cycles*10, len(cuts))
}
