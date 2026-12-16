// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package handoff

import "testing"

// Class 0 never shares an old report. Its row is the total less
// the rows for 1, 2 and 3, even when several replies remain.
func TestBalance(t *testing.T) {
	if got, ok := AtCut().Extend(); !ok || got != ExtendedAtCut() {
		t.Fatal("failed to recover 0 and 2 at the cut", got)
	}
	if n := testing.AllocsPerRun(100, func() {
		if _, ok := AtCut().Extend(); !ok {
			t.Fatal("refused at checkpoint")
		}
	}); n != 0 {
		t.Fatal("allocations per conversion", n)
	}
	var visit func(Monitor, Extended, int)
	visit = func(old Monitor, replay Extended, depth int) {
		got, ok := old.Extend()
		if old.Observe().Status != OK {
			if ok || got.Observe().Status != old.Observe().Status {
				t.Fatal("lost original failure", old, got)
			}
			return
		}
		if !ok || got != replay {
			t.Fatal("conversion differs from replay", old, got, replay)
		}
		if depth > 0 {
			for _, e := range [...]Event{Send(0), Send(1), Send(2), Send(3), Retire(0)} {
				visit(old.Step(e), replay.Step(e), depth-1)
			}
		}
	}
	visit(Monitor{}, Extended{}, 6)
}
