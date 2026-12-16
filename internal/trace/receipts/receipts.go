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
		search, next   int
	}
	byClass := make([]*history, classes)
	mate := make([]int, len(events))

	// A later narrow receipt can force an earlier broad one to use a
	// different send. In each search, the visited sends of each class
	// form a prefix. Advance before recursing so no send is tried twice.
	var assign func(int, int) bool
	assign = func(r, search int) bool {
		for _, x := range events[r].Retire {
			h := byClass[x]
			if h == nil {
				continue
			}
			if h.search != search {
				h.search, h.next = search, 0
			}
			for h.next < len(h.sends) && h.sends[h.next] < r {
				s := h.sends[h.next]
				h.next++
				if mate[s] < 0 || assign(mate[s], search) {
					mate[s], mate[r] = r, s
					return true
				}
			}
		}
		return false
	}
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
			if !assign(i, i) {
				return nil, nil, fmt.Errorf("event %d cannot retire a distinct earlier send", i)
			}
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
	var proof []Match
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
