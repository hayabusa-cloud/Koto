// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"encoding/binary"
	"flag"
	"fmt"
	"math/bits"
	"sync/atomic"
	"testing"

	"code.hybscloud.com/cove/step"
	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
)

var menuCalls = flag.String("menu-calls", "", "save lobby calls from the scheduled ballot test")

type menuReference struct {
	Arms    [2]*uint8
	Receipt uint16
	Allows  uint16
}

// Each arm lists the gaps containing withdrawals. A missing arm performs a
// compulsory close, which makes stopping the whole ballot inadmissible.
func menuReceipt(arms [2]*uint8) uint16 {
	var receipt uint16
	for _, arm := range arms {
		if arm == nil {
			return 0
		}
		events := ballotNotices(*arm)
		cut := len(events) / 2
		left := afterNotices(reviewHistory{}, events[:cut])
		right := afterNotices(reviewHistory{}, events[cut:])
		receipt |= appendMenu(left.reviews, 1<<left.Observe(), 1<<right.Observe())
	}
	return receipt
}

func menuArm(mask *uint8) kont.Eff[bool] {
	if mask == nil {
		return sess.CloseDone(true)
	}
	code := kont.Pure(true)
	events := ballotNotices(*mask)
	for i := len(events) - 1; i >= 0; i-- {
		if events[i] == withdrawNotice {
			code = kont.Then(kont.ThrowError[withdrawal, bool](withdrawal{}), code)
		} else {
			code = kont.Then(kont.Perform(kont.Ask[bool]{}), code)
		}
	}
	return code
}

type menuTable struct {
	program
	ref     menuReference
	visits  *atomic.Uint32
	control *sess.Endpoint
	pending *kont.Suspension[bool]
}

func (m *menuTable) issue() error {
	arms := m.ref.Arms
	ballot := kont.Bind(kont.Perform(kont.Ask[bool]{}), func(vote bool) kont.Eff[bool] {
		if vote {
			return menuArm(arms[0])
		}
		return menuArm(arms[1])
	})
	var err error
	m.pending, m.control, err = holdReview(ballot, menuReceipt(arms))
	return err
}

func holdReview(ballot kont.Eff[bool], receipt uint16) (*kont.Suspension[bool], *sess.Endpoint, error) {
	pending, err := parkVote(ballot)
	if err != nil {
		return nil, nil, err
	}
	var payload [2]byte
	binary.LittleEndian.PutUint16(payload[:], receipt)
	return pending, sendEvidence(payload), nil
}

func parkVote(ballot kont.Eff[bool]) (*kont.Suspension[bool], error) {
	_, view := step.Start(struct{}{}, ballot)
	_, waiting, err := takt.AdvanceSuspension(ballotAnswer{}, view)
	if !iox.IsWouldBlock(err) || waiting != view || waiting.Suspension == nil {
		return nil, fmt.Errorf("ballot did not retain its pending vote")
	}
	return waiting.Suspension, nil
}

func sendEvidence[T any](payload T) *sess.Endpoint {
	writer, reader := sess.New()
	sess.ExecExpr(writer, sess.ExprSendThen(payload, sess.ExprCloseDone(true)))
	return reader
}

func receiveEvidence[T any](reader *sess.Endpoint) T {
	return sess.ExecExpr(reader, sess.ExprRecvBind(func(v T) kont.Expr[T] { return sess.ExprCloseDone(v) }))
}

func receiveReview(reader *sess.Endpoint) uint16 {
	frame := receiveEvidence[[2]byte](reader)
	return binary.LittleEndian.Uint16(frame[:])
}

func closeReview(pending *kont.Suspension[bool]) error {
	left, right := sess.New()
	_, next, err := sess.Advance(left, pending)
	sess.ExecExpr(right, sess.ExprCloseDone(true))
	if err != nil || next != nil {
		return fmt.Errorf("review close did not finish")
	}
	return nil
}

// The successor has a session endpoint, a one-use callback and its chosen
// slot. Only the two received bytes describe the alternatives in the source.
func installMenu(reader *sess.Endpoint, pending *kont.Suspension[bool], slot uint8, vote bool) (receipt uint16, dropped, closed bool, err error) {
	receipt = receiveReview(reader)
	view := step.Observe(receipt, pending)
	drop := view.PendingIf(func(mask uint16) bool { return mask != 0 && mask&(1<<slot) == 0 })
	if drop {
		view.Discard()
		return receipt, true, false, nil
	}
	_, next := pending.Resume(vote)
	var reviews, first uint8
	for next != nil {
		switch op := next.Op().(type) {
		case kont.Ask[bool]:
			reviews++
			_, next = next.Resume(false)
		case kont.Throw[withdrawal]:
			first = reviews + 1
			next.Discard()
			next = nil
		case sess.Close:
			return receipt, false, true, closeReview(next)
		default:
			return receipt, false, false, fmt.Errorf("unexpected review operation %T", op)
		}
	}
	if first == slot {
		_, closing := kont.Step(sess.CloseDone(true))
		return receipt, false, true, closeReview(closing)
	}
	return receipt, false, false, nil
}

func (m *menuTable) install(vote bool) error {
	slot := uint8((m.visits.Add(1) - 1) % 9)
	receipt, drop, closed, err := installMenu(m.control, m.pending, slot, vote)
	if err != nil {
		return err
	}
	arm := m.ref.Arms[1]
	if vote {
		arm = m.ref.Arms[0]
	}
	wantClose := arm == nil
	if arm != nil {
		var pos uint8
		if *arm != 0 {
			pos = uint8(bits.TrailingZeros8(*arm) + 1)
		}
		wantClose = pos == slot
	}
	if receipt != m.ref.Receipt || drop != (m.ref.Allows&(1<<slot) != 0) || closed != (!drop && wantClose) {
		return fmt.Errorf("slot %d received %d, discarded %t, closed %t for vote %t", slot, receipt, drop, closed, vote)
	}
	if _, _, again := m.pending.TryResume(vote); again {
		return fmt.Errorf("spent ballot accepted a second answer")
	}
	m.pending, m.control = nil, nil
	return nil
}

func (m *menuTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, m.program, m.pending != nil, m.issue, m.install)
}

func TestScheduledBallotHandoff(t *testing.T) {
	var menus []menuReference
	if err := readJSON("testdata/review-menus.json", &menus); err != nil {
		t.Fatal(err)
	}
	if len(menus) != 8 {
		t.Fatalf("expected eight ballot menus, got %d", len(menus))
	}
	visits := make([]atomic.Uint32, len(menus))
	var tables int
	total := playBallots(t, func(p program) program {
		i := tables % len(menus)
		tables++
		return &menuTable{program: p, ref: menus[i], visits: &visits[i]}
	}, *menuCalls)
	for i := range visits {
		if visits[i].Load() != 24 {
			t.Fatalf("menu %d received %d handoffs", i, visits[i].Load())
		}
	}
	t.Logf("participants=%d room_messages=%d handoffs=%d control_payload_bytes=%d", total.Participants, total.Messages, total.Handoffs, 2*total.Handoffs)
}
