// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"flag"
	"fmt"
	"os"
	"strings"
	"sync/atomic"
	"testing"

	"code.hybscloud.com/cove"
	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	round "code.hybscloud.com/koto/examples/lobby/referee/round"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/tempo"
)

var growingCalls = flag.String("growing-calls", "", "save the lobby call history for growing reviews")
var inspectCalls = flag.String("inspect-calls", "", "save the lobby call history for reviews that split at the ballot")
var growingEvidence = flag.String("growing-evidence", "", "save both sides of growing review handoffs")

// One score ends each round. A new round requires one more camera.
type growingReview struct{ round, left uint32 }

var _ tempo.Residual[growingReview, struct{}, bool] = growingReview{}

func (r growingReview) Observe() bool { return r.left == 0 }
func (r growingReview) Step(struct{}) growingReview {
	if r.left == 0 {
		r.round++
		r.left = r.round
	} else {
		r.left--
	}
	return r
}

// Recover the cut without calling any role. The session carries only
// the number of completed replies. The ballot holds the actual value.
func reviewAt(age uint32) growingReview {
	var n uint32
	for age > n {
		age -= n + 1
		n++
	}
	return growingReview{round: n, left: n - age}
}

type growingRun struct {
	inspect bool
	issued  atomic.Uint32
	rows    [192]string
}

type growingTable struct {
	program
	reviewBallot
	run *growingRun
}

// Only the evidence crosses the session. The parked computation retains
// the value until the referee answers the ballot.
type reviewBallot struct {
	report  *sess.Endpoint
	pending cove.SuspensionView[struct{}, uint64]
}

// Record each observed operation and pass its answer to the next one.
type reviewLog struct{ strings.Builder }

func (l *reviewLog) camera(value uint64) uint64 {
	l.WriteByte('c')
	return value*33 + 1
}

func (l *reviewLog) score(value uint64) uint64 {
	l.WriteByte('s')
	return value*33 + 2
}

// Both slots share this binding before a split. Even the value in the
// suspended ballot is identical at every cut, so it cannot reveal the age.
func (l *reviewLog) inspect(value uint64) uint64 {
	l.WriteByte('i')
	return value
}

func (r *growingTable) issue() error {
	age := r.run.issued.Add(1) - 1
	var source growingReview
	var before reviewLog
	camera, score := before.camera, before.score
	if r.run.inspect {
		camera, score = before.inspect, before.inspect
	}
	value := uint64(1)
	for range age {
		if source.Observe() {
			value = score(value)
		} else {
			value = camera(value)
		}
		source = source.Step(struct{}{})
	}
	r.run.rows[age] = fmt.Sprintf("%d %s %d", age, before.String(), value)
	if err := r.park(value); err != nil {
		return err
	}
	r.report = sendEvidence(age)
	return nil
}

func (r *reviewBallot) park(value uint64) error {
	ballot := kont.Map(kont.Perform(kont.Ask[bool]{}), func(bool) uint64 { return value })
	_, view := cove.StepWith(struct{}{}, ballot)
	_, pending, err := takt.AdvanceSuspension(ballotAnswer{}, view)
	if !iox.IsWouldBlock(err) || pending != view {
		return fmt.Errorf("review changed before the ballot reply")
	}
	r.pending = pending
	return nil
}

func (r *reviewBallot) answer(vote bool) (uint64, error) {
	value, next, err := takt.AdvanceSuspension(ballotAnswer{true, vote}, r.pending)
	if err != nil || next.Suspension != nil {
		return 0, fmt.Errorf("review ballot did not resume: %v", err)
	}
	r.pending = cove.SuspensionView[struct{}, uint64]{}
	return value, nil
}

func (r *growingTable) install(vote bool) error {
	age := receiveEvidence[uint32](r.report)
	cut := reviewAt(age)
	value, err := r.answer(vote)
	if err != nil {
		return err
	}
	var after reviewLog
	// Finish the interrupted round once. The following round uses the
	// original round number even when the handoff fell just before a score.
	out := round.KotoApply(value, cut.left, after.camera, after.score)
	out = round.KotoApply(out, cut.round+1, after.camera, after.score)
	r.run.rows[age] += fmt.Sprintf(" %d %d %s %d", cut.round, cut.left, after.String(), out)
	return nil
}

func (r *growingTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, r.program, r.pending.Suspension != nil, r.issue, r.install)
}

func TestGrowingBallotHandoff(t *testing.T) {
	var unchanged growingRun
	split := growingRun{inspect: true}
	play := func(run *growingRun, record string) {
		t.Helper()
		total := playBallots(t, func(p program) program { return &growingTable{program: p, run: run} }, record)
		if run.issued.Load() != uint32(len(run.rows)) {
			t.Fatalf("issued %d growing ballots", run.issued.Load())
		}
		t.Logf("inspect=%t participants=%d handoffs=%d cuts=0..%d", run.inspect, total.Participants, total.Handoffs, len(run.rows)-1)
	}
	play(&unchanged, *growingCalls)
	play(&split, *inspectCalls)
	// One uninterrupted run supplies the slot order for both histories.
	var source growingReview
	var trace reviewLog
	values := []uint64{1}
	var cuts []growingReview
	var ends []int
	for len(cuts) < len(unchanged.rows) || len(ends) < int(cuts[len(unchanged.rows)-1].round)+2 {
		cuts = append(cuts, source)
		last := values[len(values)-1]
		if source.Observe() {
			values = append(values, trace.score(last))
			ends = append(ends, trace.Len())
		} else {
			values = append(values, trace.camera(last))
		}
		source = source.Step(struct{}{})
	}
	for i, got := range unchanged.rows {
		cut := cuts[i]
		stop := ends[cut.round+1]
		suffix := trace.String()[i:stop]
		want := fmt.Sprintf("%d %s %d %d %d %s %d", i, trace.String()[:i], values[i],
			cut.round, cut.left, suffix, values[stop])
		if got != want {
			t.Fatalf("cut %d: got %q, want %q", i, got, want)
		}
		value := uint64(1)
		for _, op := range suffix {
			value = value*33 + 1
			if op == 's' {
				value++
			}
		}
		want = fmt.Sprintf("%d %s 1 %d %d %s %d", i, strings.Repeat("i", i), cut.round, cut.left, suffix, value)
		if split.rows[i] != want {
			t.Fatalf("split at %d: got %q, want %q", i, split.rows[i], want)
		}
	}
	if *growingEvidence != "" {
		rows := append(unchanged.rows[:], split.rows[:]...)
		if err := os.WriteFile(*growingEvidence, []byte(strings.Join(rows, "\n")+"\n"), 0600); err != nil {
			t.Fatal(err)
		}
	}
}
