// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"fmt"
	"slices"

	"code.hybscloud.com/koto/examples/lobby/internal/input"
)

type liveRoute struct {
	Sender, Recipient string
	Old               int `json:"old_slots"`
	Minimum           int `json:"minimum_slots"`
	Fixed             bool
	Queued            []input.Value
}

func (q liveRoute) allows(width int) bool {
	return q.Minimum <= width && (!q.Fixed || width == q.Old)
}

type liveCut struct {
	positions [desks]int
	outgoing  [desks]liveRoute
	guard     *progressGuard
	monitor   *queueMonitor
	proposed  allocation
}

type threshold struct{ Role, Position int }
type clause []threshold

func (c clause) met(counts [desks]int) bool {
	for _, t := range c {
		if counts[t.Role] >= t.Position {
			return true
		}
	}
	return false
}

func (c clause) valid(maximum []int) bool {
	for _, t := range c {
		if t.Role < 0 || t.Role >= len(maximum) || t.Position <= 0 || t.Position > maximum[t.Role] {
			return false
		}
	}
	return true
}

type progressGuard struct {
	Slots        []int `json:"proposed_slots"`
	Maximum      []int `json:"maximum_positions"`
	Requirements []clause
}

func within(counts [desks]int, maximum []int) bool {
	for i, count := range counts {
		if count < 0 || count > maximum[i] {
			return false
		}
	}
	return true
}

func (g *progressGuard) permits(positions [desks]int) bool {
	if !within(positions, g.Maximum) {
		return false
	}
	for _, clause := range g.Requirements {
		if !clause.met(positions) {
			return false
		}
	}
	return true
}

func readLiveCut(path string, plan *[desks]prediction) (*liveCut, error) {
	var report struct {
		Format       string
		Participants []struct {
			Name string
			SHA  string `json:"source_sha256"`
		}
		Positions     map[string]int
		Routes        []liveRoute
		Authorization *progressGuard
		Monitor       *queueMonitor
	}
	if err := readJSON(path, &report); err != nil {
		return nil, err
	}
	if report.Format != "koto/fifo-resize/1" || len(report.Participants) != desks || len(report.Positions) != desks || len(report.Routes) != desks {
		return nil, fmt.Errorf("%s: expected a live cut of the eight-desk ring", path)
	}
	var cut liveCut
	cut.guard = report.Authorization
	if g := cut.guard; g != nil {
		if len(g.Slots) != desks || len(g.Maximum) != desks || g.Requirements == nil {
			return nil, fmt.Errorf("%s: incomplete progress guard", path)
		}
		for _, clause := range g.Requirements {
			if !clause.valid(g.Maximum) {
				return nil, fmt.Errorf("%s: invalid progress clause %+v", path, clause)
			}
		}
	}
	if m := report.Monitor; m != nil {
		if len(m.Maximum) != desks || len(m.Routes) != desks ||
			(cut.guard != nil && !slices.Equal(cut.guard.Maximum, m.Maximum)) {
			return nil, fmt.Errorf("%s: inconsistent queue monitor", path)
		}
		cut.monitor = &queueMonitor{Maximum: m.Maximum, Routes: make([]laneMonitor, desks)}
	}
	for i, p := range plan {
		role := report.Participants[i]
		pos, named := report.Positions[p.name]
		if role.Name != p.name || role.SHA != p.source || !named {
			return nil, fmt.Errorf("%s: desk %s differs from the installed role", path, p.name)
		}
		cut.positions[i] = pos
	}
	for j, q := range report.Routes {
		i := slices.IndexFunc(plan[:], func(p prediction) bool { return p.name == q.Sender })
		if i < 0 || q.Recipient != plan[(i+1)%desks].name || cut.outgoing[i].Sender != "" {
			return nil, fmt.Errorf("%s: unexpected or repeated route %s to %s", path, q.Sender, q.Recipient)
		}
		if q.Minimum < 0 || len(q.Queued) > q.Minimum || !q.allows(q.Old) || q.Fixed && q.Old != q.Minimum {
			return nil, fmt.Errorf("%s: inconsistent bounds on %s", path, q.Sender)
		}
		cut.outgoing[i] = q
		if cut.guard != nil {
			cut.proposed[i] = cut.guard.Slots[j]
		}
		if m := cut.monitor; m != nil {
			row := report.Monitor.Routes[j]
			if !row.valid(q, m.Maximum) || m.Maximum[i] < cut.positions[i] {
				return nil, fmt.Errorf("%s: invalid monitor for %s to %s", path, q.Sender, q.Recipient)
			}
			m.Routes[i] = row
		}
	}
	return &cut, nil
}

// Both measured cuts occur during the ten ballot actions, before close and
// release. Each peer has already checked its committed frames against its role.
func (cut *liveCut) match(r *room) error {
	for i, q := range cut.outgoing {
		sender := r.players[i].port.Frames
		receiver := r.players[(i+1)%desks].port.Frames
		if len(sender) >= len(r.plan[i].frames) || len(sender) != cut.positions[i] || r.queues[i].width() != q.Old {
			return fmt.Errorf("%s: installed position or queue width differs from the live cut", q.Sender)
		}
		// The first five frames at each desk are sends. Its successor's
		// receives remove exactly the matching prefix of those ballots.
		sent, received := min(len(sender), 5), max(len(receiver)-5, 0)
		if received > sent || len(q.Queued) != sent-received {
			return fmt.Errorf("%s: outstanding ballot count differs from the live cut", q.Sender)
		}
		for j, v := range q.Queued {
			ballot, ok := v.AsBool()
			if !ok || sender[received+j].Value != ballot {
				return fmt.Errorf("%s: outstanding ballot %d differs from the live cut", q.Sender, j)
			}
		}
	}
	return nil
}

// An extra slot at the first cut changes the next observable send.
func observeBlocked(plan *[desks]prediction, cut *liveCut, desk int) error {
	r := newRoom(plan, fourSlots(-1))
	defer r.retire()
	for i := range desks {
		if err := r.steps(i, 4); err != nil {
			return err
		}
	}
	if err := cut.match(r); err != nil {
		return err
	}
	if advanced, err := r.poll(); err != nil || advanced {
		return fmt.Errorf("expected a stopped room after 32 sends, advanced=%t, err=%v", advanced, err)
	}
	if cut.outgoing[desk].allows(5) {
		return fmt.Errorf("desk %d: the early cut allowed a fifth slot", desk)
	}
	r.queues[desk].extra = true
	if err := r.steps(desk, 1); err != nil {
		return err
	}
	if r.sends != 4*desks+1 || r.receives != 0 {
		return fmt.Errorf("adding a slot at desk %d did not commit the fifth send", desk)
	}
	return nil
}

func handoffPublished(plan *[desks]prediction, cut *liveCut) error {
	var widths allocation
	for i := range widths {
		widths[i] = 5
	}
	r := newRoom(plan, widths)
	defer r.retire()
	for _, turns := range []int{5, 4} {
		for i := range desks {
			if err := r.steps(i, turns); err != nil {
				return err
			}
		}
	}
	if err := cut.match(r); err != nil {
		return err
	}
	for i, q := range cut.outgoing {
		if q.Fixed || q.Minimum != 1 || len(q.Queued) != 1 || q.allows(0) {
			return fmt.Errorf("%s: expected one deciding vote and a minimum of one slot", q.Sender)
		}
		widths[i] = q.Minimum
	}
	// The new worker is the sole poller from here until release.
	done := make(chan error, 1)
	go func() {
		if _, err := r.shrinkPublished(widths); err != nil {
			done <- err
			return
		}
		done <- r.complete()
	}()
	return <-done
}

// Each notice belongs to this room's original installation. A desk can
// receive its final ballot, close, or release after publishing its notice.
func handoffReported(plan *[desks]prediction, cut *liveCut, book *reportAlphabet, index int) (int, error) {
	if cut.guard == nil {
		return 0, fmt.Errorf("the checked resize report needs a proposed layout")
	}
	var widths allocation
	for i, q := range cut.outgoing {
		if cut.positions[i] != 0 || q.Old != 5 || cut.proposed[i] != 1 {
			return 0, fmt.Errorf("desk %d: expected a five-to-one resize from entry", i)
		}
		widths[i] = q.Old
	}
	r := newRoom(plan, widths)
	defer r.retire()
	if err := cut.match(r); err != nil {
		return 0, err
	}
	notices := make(chan deskNotice, desks)
	for i := range desks {
		if err := r.steps(i, 5); err != nil {
			return 0, err
		}
	}
	for i := range desks {
		if err := r.steps(i, 3); err != nil {
			return 0, err
		}
		if book.symbol(i, r.players[i].port.Committed()) != 0 {
			return 0, fmt.Errorf("desk %d changed its layout report after three reads", i)
		}
	}
	drained := index % (desks + 1)
	for k := range desks {
		i := (index + k) % desks
		if err := r.steps(i, 1); err != nil {
			return 0, err
		}
		symbol := book.symbol(i, r.players[i].port.Committed())
		if symbol == 0 {
			return 0, fmt.Errorf("desk %d did not report its fourth read", i)
		}
		notices <- deskNotice{i, symbol}
		if k < drained {
			if err := r.steps(i, 1+(index+k)%3); err != nil {
				return 0, err
			}
		}
	}
	close(notices)
	type result struct {
		moved int
		err   error
	}
	finished := make(chan result, 1)
	go func() {
		var lower [desks]int
		seen := 0
		for n := range notices {
			book.deliver(&lower, n)
			seen++
			if cut.guard.permits(lower) != (seen == desks) {
				finished <- result{err: fmt.Errorf("unexpected authorization after %d desk reports", seen)}
				return
			}
		}
		moved, err := r.shrinkPublished(cut.proposed)
		if err == nil && moved != desks-drained {
			err = fmt.Errorf("transferred %d ballots with %d already consumed", moved, drained)
		}
		if err == nil {
			err = r.complete()
		}
		finished <- result{moved, err}
	}()
	out := <-finished
	return out.moved, out.err
}
