// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"sync/atomic"
	"testing"
	"time"

	"code.hybscloud.com/cove"
	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
)

var reviewCalls = flag.String("review-calls", "", "save lobby calls from the pending ballot test")

// The first worker obtains the source byte. The other fields are test
// observations from the Lean evaluator, independent of the successor.
type reviewReference struct {
	Source, Discard, Ordinary, Matched, Other uint8
}

type reviewRun struct {
	reference                                   reviewReference
	issues, installs, discards, resumes, closes atomic.Uint32
}

type reviewTable struct {
	program
	run     *reviewRun
	pending cove.SuspensionView[uint8, bool]
}

type ballotAnswer struct {
	ready, vote bool
}

func (a ballotAnswer) Dispatch(op kont.Operation) (kont.Resumed, error) {
	if _, ok := op.(kont.Ask[bool]); !ok {
		return nil, fmt.Errorf("unexpected ballot operation %T", op)
	}
	if !a.ready {
		return nil, iox.ErrWouldBlock
	}
	return a.vote, nil
}

func (r *reviewTable) issue() error {
	_, view := cove.StepWith(r.run.reference.Source, kont.Perform(kont.Ask[bool]{}))
	if view.Suspension == nil {
		return fmt.Errorf("ballot callback completed before its answer")
	}
	_, pending, err := takt.AdvanceSuspension(ballotAnswer{}, view)
	if !iox.IsWouldBlock(err) || pending != view {
		return fmt.Errorf("waiting for a ballot changed the pending callback")
	}
	r.pending = pending
	r.run.issues.Add(1)
	return nil
}

func (r *reviewTable) install(vote bool) error {
	// The successor chooses its handler after acquiring the gate. Eight
	// consecutive handoffs cover each review; the room mode also varies.
	ticket := r.run.installs.Add(1) - 1
	bit := uint8(1 << (ticket % 8))
	mode := ticket / 8 % 3
	ref := r.run.reference
	old := r.pending.Extract()
	allowed, drop := cove.CheckSuspension(r.pending.Ask(), old, func(mask uint8) bool { return mask&bit == 0 })
	if drop != (ref.Discard&bit != 0) {
		return fmt.Errorf("ordinary discard differs from the checked ballot at review %d", ticket%8)
	}
	var closed bool
	if drop {
		allowed.Discard()
		r.run.discards.Add(1)
	} else {
		got, next, err := takt.AdvanceSuspension(ballotAnswer{true, vote}, r.pending)
		if err != nil || next.Suspension != nil || got != vote {
			return fmt.Errorf("resumed ballot differs from the recorded vote")
		}
		r.run.resumes.Add(1)
		if mode == 1 {
			// The matched resumed suffix acts on a separate review session.
			// The other endpoint supplies its dual close.
			left, right := sess.New()
			closed = sess.ExecExpr(left, sess.ExprCloseDone(true))
			sess.ExecExpr(right, sess.ExprCloseDone(struct{}{}))
			r.run.closes.Add(1)
		}
	}
	expected := [...]uint8{ref.Ordinary, ref.Matched, ref.Other}
	if closed != (expected[mode]&bit != 0) {
		return fmt.Errorf("review close differs from the checked resumed stack")
	}
	if _, _, again := old.TryResume(vote); again {
		return fmt.Errorf("spent ballot accepted a second answer")
	}
	r.pending = cove.SuspensionView[uint8, bool]{}
	return nil
}

func (r *reviewTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, r.program, r.pending.Suspension != nil, r.issue, r.install)
}

func stepBallot(p *wire.Port, machine program, pending bool, issue func() error, install func(bool) error) (uint64, bool, bool, error) {
	before := len(p.Frames)
	if pending {
		if err := install(p.Frames[0].Value); err != nil {
			return 0, false, false, err
		}
	}
	site, value, done, err := machine.Step(p)
	if err == nil && before == 0 && len(p.Frames) == 1 {
		err = issue()
	}
	return site, value, done, err
}

func playBallots(t *testing.T, wrapTable func(program) program, record string) stats {
	t.Helper()
	install := func(source string) (program, error) {
		p, err := machine(source)
		if err == nil && source == "table/role.koto" {
			return wrapTable(p), nil
		}
		return p, err
	}
	n, err := readNetwork("split.json", nil)
	if err != nil {
		t.Fatal(err)
	}
	history, err := newHistory(n, 32)
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	var total stats
	for _, calls := range history.Rooms {
		s, err := room(ctx, n, "sess", true, true, nil, calls, install)
		if err != nil {
			t.Fatal(err)
		}
		total.Participants += s.Participants
		total.Messages += s.Messages
		total.Handoffs += s.Handoffs
	}
	if total.Participants != 480 || total.Messages != 896 || total.Handoffs != 192 {
		t.Fatalf("unexpected lobby totals %+v", total)
	}
	if record != "" {
		data, err := json.Marshal(history)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(record, data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	return total
}

func TestPendingBallotHandoff(t *testing.T) {
	var run reviewRun
	if err := readJSON("testdata/ballot-review.json", &run.reference); err != nil {
		t.Fatal(err)
	}
	total := playBallots(t, func(p program) program { return &reviewTable{program: p, run: &run} }, *reviewCalls)
	issues, installs := run.issues.Load(), run.installs.Load()
	drops, resumes, closes := run.discards.Load(), run.resumes.Load(), run.closes.Load()
	if issues != 192 || installs != issues || drops != 96 || resumes != 96 || closes != 32 {
		t.Fatalf("issued=%d installed=%d discarded=%d resumed=%d closed=%d", issues, installs, drops, resumes, closes)
	}
	t.Logf("participants=%d messages=%d pending=%d handoffs=%d discarded=%d resumed=%d review_closes=%d",
		total.Participants, total.Messages, issues, total.Handoffs, drops, resumes, closes)
}
