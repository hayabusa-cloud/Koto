// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody_test

import (
	"testing"

	"code.hybscloud.com/koto/examples/lobby/custody"
)

func TestConcurrentRetries(t *testing.T) {
	var g custody.Gate
	var commits int
	out := make(chan custody.Outcome, 2)
	for range 2 {
		go func() {
			_, outcome, err := g.Poll(0, func() bool { commits++; return true })
			if err != nil {
				t.Error(err)
			}
			out <- outcome
		}()
	}
	a, b := <-out, <-out
	if commits != 1 || (a != custody.Applied || b != custody.Stale) && (b != custody.Applied || a != custody.Stale) {
		t.Fatalf("commits=%d outcomes=%d,%d", commits, a, b)
	}
	g.Host(func() { commits++ })
	var seen int
	current, err := g.Take(func() { seen = commits })
	if err != nil || current != 2 || seen != 2 {
		t.Fatalf("cut=%d seen=%d err=%v", current, seen, err)
	}
	before := commits
	step := func() bool { commits++; return true }
	if _, _, err := g.Poll(3, step); err == nil {
		t.Fatal("future ticket accepted")
	}
	if _, outcome, err := g.Poll(1, step); err != nil || outcome != custody.Stale || commits != before {
		t.Fatalf("old holder changed state: %d, %v", outcome, err)
	}
	if again, outcome, err := g.Poll(current, func() bool { return false }); err != nil || outcome != custody.Refused || again != current {
		t.Fatalf("refused proposal lost the grant: %d, %d, %v", again, outcome, err)
	}
	if next, outcome, err := g.Poll(current, step); err != nil || outcome != custody.Applied || next != 3 || commits != before+1 {
		t.Fatalf("retry did not commit once: %d, %d, %v", next, outcome, err)
	}
}
