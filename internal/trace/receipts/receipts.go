// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package receipts derives the old message classes still needed at a handoff.
package receipts

import "fmt"

// Each send creates a distinct occurrence. Retire spends one earlier
// occurrence of any listed class, without revealing which one.
type Event struct {
	Send   *uint32  `json:"send"`
	Retire []uint32 `json:"retire"`
}

// Match uses event positions, including sends that repeat a class.
type Match struct{ Report, Send int }

// Derive returns possible survivors in class order and a witness for Lean.
// The union of possibilities may be larger than any single live population.
func Derive(classes int, events []Event) ([]int, []Match, error) {
	// For each class, a report can spend any send in the prefix before it.
	// Index event positions by class and keep eligibility implicit.
	type history struct {
		sends, reports []int
		used, next     int
	}
	byClass := make([]*history, classes)
	mate := make([]int, len(events))

	var visited []uint32
	var assign func(int) bool
	assign = func(r int) bool {
		// A successful search occupies one new send. Reassignments keep
		// all previous sends occupied, so the first free one is at used.
		// Even a displaced report can only use sends that preceded it.
		for _, x := range events[r].Retire {
			h := byClass[x]
			if h != nil && h.used < len(h.sends) && h.sends[h.used] < r {
				s := h.sends[h.used]
				h.used++
				mate[s], mate[r] = r, s
				return true
			}
		}
		// A narrow receipt can force an earlier broad one to move.
		// Share the search cursor so each occupied send is tried once.
		for _, x := range events[r].Retire {
			h := byClass[x]
			if h == nil {
				continue
			}
			for h.next < h.used && h.sends[h.next] < r {
				if h.next == 0 {
					visited = append(visited, x)
				}
				s := h.sends[h.next]
				h.next++
				if assign(mate[s]) {
					mate[s], mate[r] = r, s
					return true
				}
			}
		}
		return false
	}
	reports := 0
	for i, e := range events {
		switch {
		case (e.Send == nil) == (e.Retire == nil):
			return nil, nil, fmt.Errorf("event %d needs exactly one send or retire", i)
		case e.Send != nil:
			x := *e.Send
			if uint(x) >= uint(classes) {
				return nil, nil, fmt.Errorf("event %d sends unknown message %d", i, x)
			}
			mate[i] = -1
			h := byClass[x]
			if h == nil {
				h = new(history)
				byClass[x] = h
			}
			h.sends = append(h.sends, i)
		default:
			for _, x := range e.Retire {
				if uint(x) >= uint(classes) {
					return nil, nil, fmt.Errorf("event %d retires unknown message %d", i, x)
				}
				if h := byClass[x]; h != nil {
					h.reports = append(h.reports, i)
				}
			}
			if !assign(i) {
				return nil, nil, fmt.Errorf("event %d cannot retire a distinct earlier send", i)
			}
			reports++
			for _, x := range visited {
				byClass[x].next = 0
			}
			visited = visited[:0]
		}
	}

	// From any free send, a report that could have spent it can free
	// its current mate. The discovery order lets Lean check one pass.
	var queue []int
	live := make([]bool, len(events))
	for i, e := range events {
		if e.Send != nil && mate[i] < 0 {
			live[i] = true
			queue = append(queue, i)
		}
	}
	proof := make([]Match, 0, reports)
	for head := 0; head < len(queue); head++ {
		s := queue[head]
		// Only later reports can spend s. Visit that suffix in event
		// order. Earlier sends can then skip those same reports.
		h := byClass[*events[s].Send]
		j := len(h.reports)
		for j > 0 && h.reports[j-1] > s {
			j--
		}
		for _, r := range h.reports[j:] {
			next := mate[r]
			if !live[next] {
				live[next] = true
				queue = append(queue, next)
				proof = append(proof, Match{r, next})
			}
		}
		h.reports = h.reports[:j]
	}
	// The remaining receipts can spend only these remaining mates.
	for r, e := range events {
		if e.Retire != nil && !live[mate[r]] {
			proof = append(proof, Match{r, mate[r]})
		}
	}
	var pending []int
	for x, h := range byClass {
		if h == nil {
			continue
		}
		for _, s := range h.sends {
			if live[s] {
				pending = append(pending, x)
				break
			}
		}
	}
	return pending, proof, nil
}
