// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import "fmt"

type queueMonitor struct {
	Maximum []int         `json:"maximum_positions"`
	Routes  []laneMonitor `json:"routes"`
}

type laneMonitor struct {
	Depths []clause `json:"depth_requirements"`
	Growth clause   `json:"growth_requirement"`
}

func (m laneMonitor) valid(r liveRoute, maximum []int) bool {
	if m.Depths == nil || len(m.Depths) != r.Minimum || (m.Growth != nil) != r.Fixed || !m.Growth.valid(maximum) {
		return false
	}
	for _, c := range m.Depths {
		if c == nil || !c.valid(maximum) {
			return false
		}
	}
	return true
}

// All depth entries lie below the installed width. At a particular width
// the worker needs at most one clause. An empty, present clause never passes.
func (m laneMonitor) requirement(old, width int) clause {
	if width > old {
		return m.Growth
	}
	if width < len(m.Depths) {
		return m.Depths[width]
	}
	return nil
}

func (m *queueMonitor) accepts(sender, old, width int, counts [desks]int) bool {
	if width < 0 || !within(counts, m.Maximum) {
		return false
	}
	c := m.Routes[sender].requirement(old, width)
	return c == nil || c.met(counts)
}

type laneMoves struct{ unsent, copied, consumed, early, concurrentSends, occupied, notices, reordered int }

// The transfer worker waits here while another desk publishes its fifth
// ballot on a different queue. Neither endpoint of the held lane is polled.
func (r *room) fifthSend(desk int) error {
	p := r.players[desk].port
	if p.Committed() != 4 {
		return fmt.Errorf("desk %d is not ready to send its deciding vote", desk)
	}
	done := make(chan error, 1)
	go func() { done <- r.steps(desk, 1) }()
	if err := <-done; err != nil {
		return err
	}
	if p.Committed() != 5 || len(p.Frames) != 5 || !p.Frames[4].Sent || p.Frames[4].Peer != r.plan[(desk+1)%desks].name {
		return fmt.Errorf("desk %d did not commit its deciding vote to its successor", desk)
	}
	return nil
}

// Start each desk with four published votes. When a receiver reads its
// fourth vote, its producer may still have to send the fifth. Other desks
// continue to commit turns between successive lane installations.
func playMonitored(plan *[desks]prediction, cut *liveCut, book *reportAlphabet, index int) (laneMoves, error) {
	var moves laneMoves
	var widths allocation
	for i, q := range cut.outgoing {
		if cut.positions[i] != 0 || q.Old != 5 {
			return moves, fmt.Errorf("expected a five-slot ballot lane at entry for desk %d", i)
		}
		widths[i] = q.Old
	}
	r := newRoom(plan, widths)
	defer r.retire()
	if err := cut.match(r); err != nil {
		return moves, err
	}
	for i := range desks {
		if err := r.steps(i, 4); err != nil {
			return moves, err
		}
	}
	var lower [desks]int
	// Alternate a lane whose fifth ballot has been sent with one still due.
	overlap := 1 - index%2
	for k := range desks {
		b := (index + k) % desks
		if index%2 != 0 {
			b = (index + desks - k) % desks
		}
		a := (b + desks - 1) % desks
		n := r.players[b].port.Committed()
		if n < 4 || n > 5 {
			return moves, fmt.Errorf("desk %d entered its ballot reads at turn %d", b, n)
		}
		var outbox [5]deskNotice
		issued, last := 0, 0
		publish := func() {
			symbol := book.symbol(b, r.players[b].port.Committed())
			if symbol > last {
				outbox[issued] = deskNotice{b, symbol}
				issued++
				last = symbol
			}
		}
		for ; n < 8; n++ {
			if err := r.steps(b, 1); err != nil {
				return moves, err
			}
			publish()
		}
		if issued > 0 {
			book.deliver(&lower, outbox[issued-1])
		}
		if cut.monitor.accepts(a, widths[a], 1, lower) {
			return moves, fmt.Errorf("desk %d authorized one slot with only three votes read", b)
		}
		if err := r.steps(b, 1); err != nil {
			return moves, err
		}
		before := issued
		publish()
		// Deliver the newest report first, then its duplicate and older
		// messages. The worker sees only the desk and its report symbol.
		if issued == before {
			return moves, fmt.Errorf("desk %d did not report its fourth read", b)
		}
		moves.notices += issued
		newest := outbox[issued-1]
		book.deliver(&lower, newest)
		book.deliver(&lower, newest)
		for j := issued - 2; j >= 0; j-- {
			book.deliver(&lower, outbox[j])
			moves.reordered++
		}
		if !cut.monitor.accepts(a, widths[a], 1, lower) {
			return moves, fmt.Errorf("desk %d could not install one slot after its fourth read", b)
		}
		unsent := len(r.players[a].port.Frames) < 5
		if unsent {
			before := r.players[b].port.Committed()
			advanced, err := r.step(b)
			if advanced || err != nil || r.players[b].port.Committed() != before {
				return moves, fmt.Errorf("desk %d committed an unpublished final ballot", b)
			}
		} else if k != overlap && (index+k)%3 != 0 {
			// This report may already predate consumption, close, or release.
			if err := r.steps(b, 1+(index+k)%3); err != nil {
				return moves, err
			}
		}
		for _, p := range r.players {
			if p.port.Committed() < 9 {
				moves.early++
				break
			}
		}
		var whileHeld func() error
		if k == overlap {
			other := (b + 2) % desks
			whileHeld = func() error { return r.fifthSend(other) }
		}
		n, err := r.installSingle(a, whileHeld)
		if err != nil {
			return moves, err
		}
		if k == overlap {
			moves.concurrentSends++
			moves.occupied += n
		}
		switch {
		case n == 1:
			moves.copied++
		case unsent:
			moves.unsent++
		default:
			moves.consumed++
		}
	}
	return moves, r.complete()
}
