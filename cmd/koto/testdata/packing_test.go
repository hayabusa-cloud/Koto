// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package handoff

import "testing"

func TestPacking(t *testing.T) {
	// Sends 0,1,1,2,3. In slot order the pair {0,1} displaces the
	// contributions of both {0} and {2}. The new row needs all four
	// replies from {0,1,2} before class 3 can be retired on its own.
	m := AtCut()
	want := ExtendedAtCut()
	got, ok := m.Extend()
	if !ok || got != want {
		t.Fatal("conversion differs from replay", got, want)
	}
	if got.Step(Retire(5)).Observe().Remaining != 4 ||
		got.Step(Retire(5)).Step(Retire(5)).Observe().Status != Impossible {
		t.Fatal("new report must retire class 3 exactly once")
	}
	if n := testing.AllocsPerRun(100, func() {
		if v, ok := m.Extend(); !ok || v != want {
			t.Fatal(v)
		}
	}); n != 0 {
		t.Fatal("conversion allocated", n)
	}

	// Every singleton is stored. With no retirements, all four
	// multiplicities are known, including absent classes and ties.
	for counts := range 256 {
		var old Monitor
		var full Extended
		for i := range 4 {
			for range (counts >> (2 * i)) & 3 {
				old = old.Step(Send(i))
				full = full.Step(Send(i))
			}
		}
		if v, ok := old.Extend(); !ok || v != full {
			t.Fatal("lost a disjoint contribution", counts, v, full)
		}
	}
}
