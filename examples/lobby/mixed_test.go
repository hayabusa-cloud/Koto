// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"flag"
	"fmt"
	"math/bits"
	"sync/atomic"
	"testing"

	"code.hybscloud.com/cove/step"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/sess"
)

var mixedCalls = flag.String("mixed-calls", "", "save lobby calls for ballots with leave and timeout")

const (
	leaveOffer uint8 = 1 << iota
	timeoutOffer
	reviewOffer
	allOffers = leaveOffer | timeoutOffer | reviewOffer
)

type offerChange struct {
	label uint8
	add   bool
}

type localOffers uint8

func (o localOffers) Observe() uint8 { return uint8(o) }

func (o localOffers) Step(c offerChange) localOffers {
	if c.add {
		return o | localOffers(c.label)
	}
	return o &^ localOffers(c.label)
}

// Each author edits its own source alternatives and sends one snapshot.
// The menu always includes an ordinary return, also when all offers have gone.
func publishOffers(menu uint8) *sess.Endpoint {
	changes := []offerChange{{leaveOffer, true}, {timeoutOffer, true}, {reviewOffer, true}}
	for _, label := range []uint8{leaveOffer, timeoutOffer, reviewOffer} {
		changes = append(changes, offerChange{label, menu&label != 0})
	}
	return sendEvidence(afterNotices(localOffers(0), changes).Observe())
}

type leaveBallot struct{}
type timeoutBallot struct{}

func originalArm(left, right uint8, ticket uint32, vote bool) uint8 {
	if vote {
		ticket++
	}
	index := int(ticket % uint32(1+bits.OnesCount8(left)+bits.OnesCount8(right)))
	for _, menu := range [2]uint8{left, right} {
		for menu != 0 && index > 0 {
			label := uint8(1) << bits.TrailingZeros8(menu)
			index--
			if index == 0 {
				return label
			}
			menu &^= label
		}
	}
	return 0
}

func originalVote(left, right uint8, ticket uint32) kont.Eff[bool] {
	return kont.Bind(kont.Perform(kont.Ask[bool]{}), func(vote bool) kont.Eff[bool] {
		switch originalArm(left, right, ticket, vote) {
		case leaveOffer:
			return kont.ThrowError[leaveBallot, bool](leaveBallot{})
		case timeoutOffer:
			return kont.ThrowError[timeoutBallot, bool](timeoutBallot{})
		case reviewOffer:
			return kont.Then(kont.Perform(kont.Ask[bool]{}), kont.Pure(true))
		default:
			return kont.Pure(true)
		}
	})
}

type mixedDecision struct {
	compatible, dropped bool
	arm                 uint8
}

// The successor selects the discard description after both reports arrive.
// Resumption always spends the original saved vote.
func installOffers(reports [2]*sess.Endpoint, vote *kont.Suspension[bool], query uint8, answer bool) (mixedDecision, error) {
	left := receiveEvidence[uint8](reports[0])
	right := receiveEvidence[uint8](reports[1])
	available := left | right
	decision := mixedDecision{compatible: available == allOffers}
	view := step.Observe(available, vote)
	drop := view.PendingIf(func(menu uint8) bool {
		if query == 0 { // identity permits the ordinary return
			return true
		}
		if decision.compatible { // the proposed path matches each of the three tests
			return false
		}
		return menu&(1<<(query-1)) == 0
	})
	if drop {
		view.Discard()
		decision.dropped = true
		return decision, nil
	}
	_, next := vote.Resume(answer)
	if next == nil {
		return decision, nil
	}
	switch op := next.Op().(type) {
	case kont.Throw[leaveBallot]:
		decision.arm = leaveOffer
		next.Discard()
	case kont.Throw[timeoutBallot]:
		decision.arm = timeoutOffer
		next.Discard()
	case kont.Ask[bool]:
		decision.arm = reviewOffer
		if _, after := next.Resume(true); after != nil {
			return decision, fmt.Errorf("a singleton review produced another request")
		}
	default:
		return decision, fmt.Errorf("unexpected ballot request %T", op)
	}
	return decision, nil
}

// The fixture lists numeric arms. A []uint8 would decode as base64.
type ballotArm uint8

type mixedRow struct {
	Left, Right, Original, Proposed uint8
	Compatible                      bool
	Arms                            []ballotArm
}

type mixedRun struct {
	rows    []mixedRow
	tickets atomic.Uint32
	updates atomic.Uint32
	drops   atomic.Uint32
	arms    [8]atomic.Uint32
}

type mixedTable struct {
	program
	run     *mixedRun
	ticket  uint32
	pending *kont.Suspension[bool]
	reports [2]*sess.Endpoint
}

func (t *mixedTable) issue() error {
	t.ticket = t.run.tickets.Add(1) - 1
	row := t.run.rows[t.ticket%64]
	pending, err := parkVote(originalVote(row.Left, row.Right, t.ticket))
	if err != nil {
		return err
	}
	t.pending = pending
	t.reports = [2]*sess.Endpoint{publishOffers(row.Left), publishOffers(row.Right)}
	return nil
}

func (t *mixedTable) install(answer bool) error {
	query := uint8((t.ticket/64 + t.ticket) % 4)
	got, err := installOffers(t.reports, t.pending, query, answer)
	if err != nil {
		return err
	}
	// Only the oracle sees the original menus and the checked Lean row.
	row := t.run.rows[t.ticket%64]
	if got.compatible != row.Compatible || got.dropped != (row.Original&(1<<query) != 0) ||
		got.compatible && got.dropped != (row.Proposed&(1<<query) != 0) {
		return fmt.Errorf("menus %d and %d, query %d yielded %+v", row.Left, row.Right, query, got)
	}
	if got.compatible {
		t.run.updates.Add(1)
	}
	if got.dropped {
		t.run.drops.Add(1)
	} else {
		index := t.ticket
		if answer {
			index++
		}
		if expected := row.Arms[index%uint32(len(row.Arms))]; ballotArm(got.arm) != expected {
			return fmt.Errorf("resumed arm %d, expected %d", got.arm, expected)
		}
		t.run.arms[got.arm].Add(1)
	}
	if _, _, again := t.pending.TryResume(answer); again {
		return fmt.Errorf("a spent mixed ballot accepted a second answer")
	}
	t.pending, t.reports = nil, [2]*sess.Endpoint{}
	return nil
}

func (t *mixedTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, t.program, t.pending != nil, t.issue, t.install)
}

func TestMixedBallotHandoff(t *testing.T) {
	var run mixedRun
	if err := readJSON("testdata/mixed-ballots.json", &run.rows); err != nil {
		t.Fatal(err)
	}
	if len(run.rows) != 64 {
		t.Fatalf("got %d pairs of menus, expected 64", len(run.rows))
	}
	total := playBallots(t, func(p program) program { return &mixedTable{program: p, run: &run} }, *mixedCalls)
	if run.tickets.Load() != 192 || run.updates.Load() != 81 || run.drops.Load() == 0 {
		t.Fatalf("got %d votes, %d compatible edits and %d discards", run.tickets.Load(), run.updates.Load(), run.drops.Load())
	}
	for _, arm := range []uint8{0, leaveOffer, timeoutOffer, reviewOffer} {
		if run.arms[arm].Load() == 0 {
			t.Fatalf("the original arm %d never resumed", arm)
		}
	}
	t.Logf("participants=%d handoffs=%d compatible=%d discards=%d resumes=%d", total.Participants, total.Handoffs, run.updates.Load(), run.drops.Load(), run.tickets.Load()-run.drops.Load())
}
