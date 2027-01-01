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

var routeCalls = flag.String("route-calls", "", "save lobby calls from two-route ballot handoffs")

type routeReference struct {
	Arms   [2]uint16
	Allows uint32
}

type routeTable struct {
	program
	ref     routeReference
	start   uint32
	visits  *atomic.Uint32
	pending *kont.Suspension[bool]
	control *sess.Endpoint
}

type routeArm struct{ side, gap int }

func selectArm(menus [2]uint16, ticket uint32, vote bool) routeArm {
	total := bits.OnesCount16(menus[0]) + bits.OnesCount16(menus[1])
	if total == 0 {
		return routeArm{-1, -1}
	}
	if vote {
		ticket++
	}
	i := int(ticket % uint32(total))
	for side, mask := range menus {
		for gap := range 9 {
			if mask&(1<<gap) != 0 {
				if i == 0 {
					return routeArm{side, gap}
				}
				i--
			}
		}
	}
	panic("ballot alternative missing")
}

func (a routeArm) play() kont.Eff[bool] {
	if a.side < 0 {
		return sess.CloseDone(true)
	}
	body := kont.Pure(true)
	for i := 7; i >= 0; i-- {
		if i < 6 {
			body = kont.Then(kont.Perform(kont.Ask[bool]{}), body)
		} else if i == 6 {
			if a.side == 0 {
				body = kont.Then(kont.Perform(kont.Ask[uint16]{}), body)
			} else {
				body = kont.Then(kont.Perform(kont.Ask[struct{}]{}), body)
			}
		}
		if a.gap == i {
			body = kont.Then(kont.ThrowError[withdrawal, bool](withdrawal{}), body)
		}
	}
	return body
}

func (t *routeTable) issue() error {
	menus, ticket := t.ref.Arms, t.visits.Load()
	source := kont.Bind(kont.Perform(kont.Ask[bool]{}), func(vote bool) kont.Eff[bool] {
		return selectArm(menus, ticket, vote).play()
	})
	report := joinRoutes(reviewRoute(menus[0]), reviewRoute(menus[1]))
	var err error
	t.pending, t.control, err = holdReview(source, report.encode())
	return err
}

type routeResult struct {
	dropped, closed, withdrawn bool
	reviews                    int
	final                      string
}

// Once installed, the worker can consult only the receipt, the pending vote
// and its local query. A resumed withdrawal abandons the unanswerable tail.
func installRoute(reader *sess.Endpoint, pending *kont.Suspension[bool], q int, vote bool) (routeReport, routeResult, error) {
	code := receiveReview(reader)
	report, valid := decodeRoute(code)
	var result routeResult
	if !valid {
		return report, result, fmt.Errorf("unknown ballot receipt %d", code)
	}
	view := step.Observe(report, pending)
	allow := view.PendingIf(func(r routeReport) bool { return r.allows(q) })
	if allow {
		view.Discard()
		result.dropped = true
		return report, result, nil
	}
	_, next := pending.Resume(vote)
	for next != nil {
		switch op := next.Op().(type) {
		case kont.Ask[bool]:
			result.reviews++
			_, next = next.Resume(false)
		case kont.Ask[uint16]:
			result.reviews++
			result.final = "movement"
			_, next = next.Resume(uint16(0))
		case kont.Ask[struct{}]:
			result.reviews++
			result.final = "score"
			_, next = next.Resume(struct{}{})
		case kont.Throw[withdrawal]:
			next.Discard()
			result.withdrawn = true
			return report, result, nil
		case sess.Close:
			result.closed = true
			return report, result, closeReview(next)
		default:
			return report, result, fmt.Errorf("unexpected route operation %T", op)
		}
	}
	return report, result, nil
}

func (t *routeTable) install(vote bool) error {
	ticket := t.visits.Add(1) - 1
	q := int((ticket + t.start) % routeTests)
	report, result, err := installRoute(t.control, t.pending, q, vote)
	if err != nil {
		return err
	}
	// Only the test oracle reads the issuer's alternatives and the proved fixture.
	arm := selectArm(t.ref.Arms, ticket, vote)
	var want routeResult
	switch {
	case t.ref.Allows&(1<<q) != 0:
		want.dropped = true
	case arm.side < 0:
		want.closed = true
	default:
		want.withdrawn = arm.gap < 8
		want.reviews = min(arm.gap, 7)
		if want.reviews == 7 {
			want.final = [2]string{"movement", "score"}[arm.side]
		}
	}
	if report.answers() != t.ref.Allows || result != want {
		return fmt.Errorf("query %d yielded %x, %+v; expected %x, %+v", q, report.answers(), result, t.ref.Allows, want)
	}
	if _, _, again := t.pending.TryResume(vote); again {
		return fmt.Errorf("spent route ballot accepted another answer")
	}
	t.pending, t.control = nil, nil
	return nil
}

func (t *routeTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, t.program, t.pending != nil, t.issue, t.install)
}

func TestRouteBallotHandoff(t *testing.T) {
	var menus []routeReference
	if err := readJSON("testdata/route-ballots.json", &menus); err != nil {
		t.Fatal(err)
	}
	if len(menus) != 8 {
		t.Fatalf("expected eight route ballots, got %d", len(menus))
	}
	visits := make([]atomic.Uint32, len(menus))
	var tables int
	total := playBallots(t, func(p program) program {
		i := tables % len(menus)
		tables++
		return &routeTable{program: p, ref: menus[i], start: uint32(i * 3), visits: &visits[i]}
	}, *routeCalls)
	for i := range visits {
		if visits[i].Load() != 24 {
			t.Fatalf("ballot %d received %d votes", i, visits[i].Load())
		}
	}
	t.Logf("participants=%d room_messages=%d handoffs=%d control_payload_bytes=%d", total.Participants, total.Messages, total.Handoffs, 2*total.Handoffs)
}
