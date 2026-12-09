// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"flag"
	"fmt"
	"math/bits"
	"os"
	"strings"
	"sync/atomic"
	"testing"

	"code.hybscloud.com/cove"
	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/tempo"
)

var cycleCalls = flag.String("cycle-calls", "", "save the lobby call history for recurring reviews")
var cycleEvidence = flag.String("cycle-evidence", "", "save the observed requests and session closes")

type reviewRequest struct {
	kont.Phantom[struct{}]
	score bool
}

// The low three bits record one period starting at the first request.
type reviewCycle uint8

var _ tempo.Residual[reviewCycle, struct{}, bool] = reviewCycle(0)

func (r reviewCycle) Observe() bool { return r&1 != 0 }
func (r reviewCycle) Step(struct{}) reviewCycle {
	return r>>1 | (r&1)<<2
}

func (r reviewCycle) callback() kont.Eff[bool] {
	return kont.Bind(kont.Perform(reviewRequest{score: r.Observe()}), func(reply struct{}) kont.Eff[bool] {
		return r.Step(reply).callback()
	})
}

type cycleRun struct {
	issued atomic.Uint32
	rows   [192]string
}

type cycleTable struct {
	program
	run     *cycleRun
	ticket  uint32
	pending cove.SuspensionView[struct{}, bool]
	report  *sess.Endpoint
}

func (r *cycleTable) issue() error {
	r.ticket = r.run.issued.Add(1) - 1
	source := reviewCycle(r.ticket / 8 % 8)
	ballot := kont.Bind(kont.Perform(kont.Ask[bool]{}), func(bool) kont.Eff[bool] {
		return source.callback()
	})
	_, view := cove.StepWith(struct{}{}, ballot)
	_, pending, err := takt.AdvanceSuspension(ballotAnswer{}, view)
	if !iox.IsWouldBlock(err) || pending != view {
		return fmt.Errorf("review changed while waiting for the ballot")
	}
	r.pending = pending
	r.report = sendEvidence(uint8(source))
	return nil
}

// Observe the actual requests until the shallow test has an answer. The
// return-only test for the empty word can stop at the first visible request.
func playCycle(pending *kont.Suspension[bool], want reviewCycle, length int, returnOnly bool) (string, bool, error) {
	var seen strings.Builder
	for i := 0; i < length; i++ {
		if pending == nil {
			return "", false, fmt.Errorf("review returned after %d requests", i)
		}
		op, ok := pending.Op().(reviewRequest)
		if !ok {
			return "", false, fmt.Errorf("unexpected recurring request %T", pending.Op())
		}
		if op.score {
			seen.WriteByte('s')
		} else {
			seen.WriteByte('c')
		}
		if returnOnly || op.score != want.Observe() {
			pending.Discard()
			return seen.String(), false, nil
		}
		if i+1 == length {
			pending.Discard()
			_, closing := kont.Step(sess.CloseDone(true))
			return seen.String(), true, closeReview(closing)
		}
		_, pending = pending.Resume(struct{}{})
		want = want.Step(struct{}{})
	}
	return "", false, fmt.Errorf("a prefix observer needs a request")
}

func (r *cycleTable) install(vote bool) error {
	original := reviewCycle(receiveEvidence[uint8](r.report))
	revision := reviewCycle(r.ticket % 8)
	same := original == revision
	round := r.ticket / 64
	want := revision
	length := 3
	if !same {
		length = bits.TrailingZeros8(uint8(original^revision)) + 1
	}
	if round == 1 {
		// This receiver chooses its prefix using only its own proposed schedule.
		length = int(revision)%3 + 1
	}
	if round == 2 {
		want = original
		length += 6
	}
	returnOnly := round == 0 && same
	old := r.pending.Extract()
	view, allowed := cove.CheckSuspension(original, old, func(source reviewCycle) bool {
		mask := reviewCycle(1<<min(length, 3) - 1)
		return returnOnly || (source^want)&mask != 0
	})
	// The first round executes the test even when an early discard would be legal.
	dropped := round == 1 && allowed
	seen := "-"
	closed := false
	if dropped {
		view.Discard()
	} else {
		_, next, err := takt.AdvanceSuspension(ballotAnswer{true, vote}, r.pending)
		if err != nil {
			return err
		}
		seen, closed, err = playCycle(next.Suspension, want, length, returnOnly)
		if err != nil {
			return err
		}
		if closed == allowed {
			return fmt.Errorf("ticket %d: installed handler disagrees with the source report", r.ticket)
		}
	}
	if _, _, live := old.TryResume(vote); live {
		return fmt.Errorf("ticket %d: spent ballot accepted a second reply", r.ticket)
	}
	r.run.rows[r.ticket] = fmt.Sprintf("%d %d %t %t %t %s", original, revision, same, dropped, closed, seen)
	r.pending = cove.SuspensionView[struct{}, bool]{}
	return nil
}

func (r *cycleTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, r.program, r.pending.Suspension != nil, r.issue, r.install)
}

func TestCyclicBallotHandoff(t *testing.T) {
	var run cycleRun
	total := playBallots(t, func(p program) program { return &cycleTable{program: p, run: &run} }, *cycleCalls)
	if run.issued.Load() != uint32(len(run.rows)) {
		t.Fatalf("issued %d recurring ballots", run.issued.Load())
	}
	for ticket, row := range run.rows {
		if row == "" {
			t.Fatalf("missing result for recurring ballot %d", ticket)
		}
	}
	if *cycleEvidence != "" {
		if err := os.WriteFile(*cycleEvidence, []byte(strings.Join(run.rows[:], "\n")+"\n"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("participants=%d handoffs=%d schedules=%d", total.Participants, total.Handoffs, 8)
}
