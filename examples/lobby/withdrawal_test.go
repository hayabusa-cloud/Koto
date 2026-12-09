// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"flag"
	"fmt"
	"sync/atomic"
	"testing"

	"code.hybscloud.com/cove"
	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/takt"
)

var withdrawalCalls = flag.String("withdrawal-calls", "", "prefix for the original and revised lobby call histories")

type withdrawal struct{}

type withdrawalRun struct {
	reference [4]string
	votes     [2]atomic.Uint32
	hidden    atomic.Uint32
}

type withdrawalTable struct {
	program
	ballot  kont.Cont[kont.Resumed, bool]
	pending cove.SuspensionView[struct{}, bool]
	run     *withdrawalRun
}

// Both sources await the vote. The revision adds a review after withdrawal.
func (r *withdrawalRun) source(revised bool) kont.Cont[kont.Resumed, bool] {
	return kont.Bind(kont.Perform(kont.Ask[bool]{}), func(vote bool) kont.Cont[kont.Resumed, bool] {
		if vote {
			return kont.Perform(kont.Ask[bool]{})
		}
		stop := kont.ThrowError[withdrawal, bool](withdrawal{})
		if revised {
			return kont.Bind(stop, func(bool) kont.Cont[kont.Resumed, bool] {
				r.hidden.Add(1)
				return kont.Perform(kont.Ask[bool]{})
			})
		}
		return stop
	})
}

func (r *withdrawalTable) issue() error {
	_, view := cove.StepWith(struct{}{}, r.ballot)
	if view.Suspension == nil {
		return fmt.Errorf("expected a pending ballot")
	}
	_, pending, err := takt.AdvanceSuspension(ballotAnswer{}, view)
	if !iox.IsWouldBlock(err) || pending != view {
		return fmt.Errorf("waiting for the ballot changed its suspension")
	}
	r.pending = pending
	return nil
}

// The successor uses the same stopping driver for either source. Raw Go
// suspensions can accept a reply; this driver consumes a withdrawal by discard.
func (r *withdrawalTable) install(vote bool) error {
	_, next, err := takt.AdvanceSuspension(ballotAnswer{true, vote}, r.pending)
	if err != nil || next.Suspension == nil {
		return fmt.Errorf("ballot produced no request after handoff")
	}
	var group int
	if vote {
		group = 1
	}
	ordinal := r.run.votes[group].Add(1) - 1
	reply := ordinal%2 != 0
	var outcome string
	switch next.Op().(type) {
	case kont.Throw[withdrawal]:
		next.Extract().Discard()
		outcome = "withdrawn"
	case kont.Ask[bool]:
		value, done, err := takt.AdvanceSuspension(ballotAnswer{true, reply}, next)
		if err != nil || done.Suspension != nil {
			return fmt.Errorf("review did not return")
		}
		outcome = "no"
		if value {
			outcome = "yes"
		}
	default:
		return fmt.Errorf("unexpected ballot request %T", next.Op())
	}
	if _, _, again := next.Extract().TryResume(reply); again {
		return fmt.Errorf("spent ballot request resumed twice")
	}
	index := 2*group + int(ordinal%2)
	if want := r.run.reference[index]; outcome != want {
		return fmt.Errorf("vote %t, review %t produced %s, want %s", vote, reply, outcome, want)
	}
	r.pending = cove.SuspensionView[struct{}, bool]{}
	return nil
}

func (r *withdrawalTable) Step(p *wire.Port) (uint64, bool, bool, error) {
	return stepBallot(p, r.program, r.pending.Suspension != nil, r.issue, r.install)
}

func TestWithdrawnBallotHandoff(t *testing.T) {
	var want map[string][4]string
	if err := readJSON("testdata/withdrawal.json", &want); err != nil {
		t.Fatal(err)
	}
	for _, version := range []string{"original", "revised"} {
		t.Run(version, func(t *testing.T) {
			run := withdrawalRun{reference: want[version]}
			var record string
			if *withdrawalCalls != "" {
				record = *withdrawalCalls + "-" + version + ".json"
			}
			total := playBallots(t, func(p program) program {
				return &withdrawalTable{program: p, ballot: run.source(version == "revised"), run: &run}
			}, record)
			withdrawn, reviewed := run.votes[0].Load(), run.votes[1].Load()
			if withdrawn != 32 || reviewed != 160 || run.hidden.Load() != 0 {
				t.Fatalf("withdrawn=%d reviewed=%d hidden reviews=%d", withdrawn, reviewed, run.hidden.Load())
			}
			t.Logf("participants=%d messages=%d handoffs=%d withdrawn=%d reviewed=%d", total.Participants, total.Messages, total.Handoffs, withdrawn, reviewed)
		})
	}
}

// A raw host that answers a throw makes the hidden review reachable.
func TestRawWithdrawalReply(t *testing.T) {
	for _, revised := range []bool{false, true} {
		var run withdrawalRun
		_, ask := kont.Step(run.source(revised))
		_, thrown := ask.Resume(false)
		if _, ok := thrown.Op().(kont.Throw[withdrawal]); !ok {
			t.Fatalf("expected withdrawal, got %T", thrown.Op())
		}
		value, more := thrown.Resume(true)
		if revised {
			if more == nil || run.hidden.Load() != 1 {
				t.Fatal("answering the revised withdrawal missed its saved review")
			}
			if _, ok := more.Op().(kont.Ask[bool]); !ok {
				t.Fatalf("expected a review, got %T", more.Op())
			}
			more.Discard()
		} else if !value || more != nil {
			t.Fatal("answering the original withdrawal did not return directly")
		}
	}
}
