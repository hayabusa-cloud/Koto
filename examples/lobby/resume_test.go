// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	_ "embed"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	resume "code.hybscloud.com/koto/examples/lobby/referee/resume"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/tempo"
)

var resumeCalls = flag.String("resume-calls", "", "save the lobby call histories for both review installations")
var resumeEvidence = flag.String("resume-evidence", "", "save the observed prefixes, phases and resumed reviews")

//go:embed referee/resume/retention.json
var retention []byte

// All four sites run the same six-position source with different names.
// Retain governs the next move. Reports governs just this site's callbacks.
type reviewSite struct {
	Increment       []string
	Next            []int
	Reports, Retain int
}

type reviewPlan struct {
	Entry int
	Sites []reviewSite
}

type reviewPhase struct {
	site *reviewSite
	rank uint8
}

var _ tempo.Residual[reviewPhase, struct{}, uint8] = reviewPhase{}

func (p reviewPhase) Observe() uint8 { return p.rank }

func (p reviewPhase) Step(struct{}) reviewPhase {
	p.rank = uint8((int(p.rank) + 1) % p.site.Retain)
	return p
}

func (plan *reviewPlan) move(from, to int, report uint8) (reviewPhase, error) {
	if !slices.Contains(plan.Sites[from].Next, to) {
		return reviewPhase{}, fmt.Errorf("review move %d to %d is unavailable", from, to)
	}
	dest := &plan.Sites[to]
	return reviewPhase{dest, uint8(int(report) % dest.Retain)}, nil
}

func (p reviewPhase) role(log *reviewLog, offset int) func(uint64) uint64 {
	switch p.site.Increment[(int(p.rank)+offset)%p.site.Reports] {
	case "camera":
		return log.camera
	case "score":
		return log.score
	case "inspect":
		return log.inspect
	default:
		panic("unknown review role")
	}
}

type resumeRun struct {
	plan        *reviewPlan
	destination int
	issued      atomic.Uint32
	rows        [192]string
}

type resumeTable struct {
	program
	reviewBallot
	run *resumeRun
	log *string
}

func (r *resumeTable) issue() error {
	cut := r.run.issued.Add(1) - 1
	var before reviewLog
	phase := reviewPhase{site: &r.run.plan.Sites[r.run.plan.Entry]}
	value := uint64(1)
	for range cut {
		value = phase.role(&before, 0)(value)
		phase = phase.Step(struct{}{})
	}
	if err := r.park(value); err != nil {
		return err
	}
	r.report = sendEvidence(phase.Observe())
	r.log = &r.run.rows[cut]
	*r.log = fmt.Sprintf("%d %s %d", cut, before.String(), value)
	return nil
}

func (r *resumeTable) install(vote bool) error {
	plan := r.run.plan
	first := receiveEvidence[uint8](r.report)
	desk, err := plan.move(plan.Entry, 1, first)
	if err != nil {
		return err
	}
	value, err := r.answer(vote)
	if err != nil {
		return err
	}
	// The inspection consumes one reply. Send its new phase before
	// learning which referee will take the next call.
	var after reviewLog
	value = desk.role(&after, 0)(value)
	next := sendEvidence(desk.Step(struct{}{}).Observe())
	second := receiveEvidence[uint8](next)
	referee, err := plan.move(1, r.run.destination, second)
	if err != nil {
		return err
	}
	var roles [6]func(uint64) uint64
	for i := range roles {
		roles[i] = referee.role(&after, i)
	}
	for range 3 {
		value = resume.KotoApply(value, roles[0], roles[1], roles[2], roles[3], roles[4], roles[5])
	}
	*r.log += fmt.Sprintf(" %d %d %d %s %d", first, second, referee.Observe(), after.String(), value)
	return nil
}

func (r *resumeTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, r.program, r.pending.Suspension != nil, r.issue, r.install)
}

func TestResumeBallotHandoff(t *testing.T) {
	t.Run("transfer", testPreparedTransfer)
	var plan reviewPlan
	if err := json.Unmarshal(retention, &plan); err != nil {
		t.Fatal(err)
	}
	if _, err := plan.move(0, 2, 0); err == nil {
		t.Fatal("skipped the required inspection")
	}
	for rank := range uint8(6) {
		terminal, err := plan.move(1, 3, rank)
		if err != nil || terminal.Observe() != 0 {
			t.Fatalf("terminal inspection kept rank %d: %v", rank, err)
		}
	}
	var evidence []string
	for i, pattern := range []string{"cs", "ccs"} {
		run := &resumeRun{plan: &plan, destination: []int{0, 2}[i]}
		record := *resumeCalls
		if record != "" {
			record += "-" + pattern + ".json"
		}
		total := playBallots(t, func(p program) program { return &resumeTable{program: p, run: run} }, record)
		if run.issued.Load() != uint32(len(run.rows)) {
			t.Fatalf("issued %d review ballots", run.issued.Load())
		}
		prefix := strings.Repeat("cs", len(run.rows)/2)
		future := strings.Repeat(pattern, (len(run.rows)+19)/len(pattern))
		fold := func(value uint64, word string) uint64 {
			for _, op := range word {
				value = value*33 + 1
				if op == 's' {
					value++
				}
			}
			return value
		}
		for cut, got := range run.rows {
			before, after := prefix[:cut], future[cut+1:cut+19]
			value := fold(1, before)
			retained := (cut + 1) % 6
			if pattern == "ccs" {
				retained %= 3
			}
			want := fmt.Sprintf("%d %s %d %d %d %d i%s %d", cut, before, value, cut%6, (cut+1)%6, retained, after, fold(value, after))
			if got != want {
				t.Fatalf("pattern %s cut %d: got %q, want %q", pattern, cut, got, want)
			}
		}
		evidence = append(evidence, run.rows[:]...)
		t.Logf("pattern=%s participants=%d handoffs=%d cuts=0..%d", pattern, total.Participants, total.Handoffs, len(run.rows)-1)
	}
	if *resumeEvidence != "" {
		if err := os.WriteFile(*resumeEvidence, []byte(strings.Join(evidence, "\n")+"\n"), 0600); err != nil {
			t.Fatal(err)
		}
	}
}

//go:embed referee/resume/transfer.json
var transfer []byte

// The two-view site normally discards parity. Keep the option to
// restore one view per score after a visit to the final desk.
func testPreparedTransfer(t *testing.T) {
	var plan reviewPlan
	var change struct {
		Required int
		Sites    []struct{ Retain, Prepared, Additional int }
	}
	if err := json.Unmarshal(retention, &plan); err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(transfer, &change); err != nil {
		t.Fatal(err)
	}
	for i, row := range change.Sites {
		if row.Retain != plan.Sites[i].Retain || row.Prepared != row.Retain*row.Additional {
			t.Fatalf("wrong transfer at site %d: %+v", i, row)
		}
		plan.Sites[i].Retain = row.Prepared
	}
	for rank := range uint8(plan.Sites[1].Retain) {
		review, err := plan.move(1, 2, rank)
		if err != nil {
			t.Fatal(err)
		}
		// All cuts in a six-call block, including a partial block.
		for cut := range 7 {
			desk, err := plan.move(2, 3, review.Observe())
			if err != nil {
				t.Fatal(err)
			}
			// One inspection before switching back to the original roles.
			next := int(desk.Step(struct{}{}).Observe()) % change.Required
			got := plan.Sites[plan.Entry].Increment[next]
			want := []string{"camera", "score"}[(int(rank)+cut+1)%2]
			if got != want {
				t.Fatalf("rank %d cut %d: got %s, want %s", rank, cut, got, want)
			}
			review = review.Step(struct{}{})
		}
	}
}
