// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package handoff

import "testing"

// The old worker tracks all singleton rows. Its remaining reply
// could be 0 or 1. An extra retirement can make 2 possible too.
func TestConnected(t *testing.T) {
	a := AtCut()
	b := a.Step(Retire(1)).Step(Send(2))
	if a.Observe().Status != OK || a != b {
		t.Fatal("expected the same old table", a, b)
	}
	x := ExtendedAtCut()
	y := x.Step(Retire(1)).Step(Send(2))
	// The new report can retire class 2 alone. Only the second
	// history has an assignment with two replies of that class.
	if x.Step(Retire(3)).Step(Retire(3)).Observe().Status != Impossible ||
		y.Step(Retire(3)).Step(Retire(3)).Observe().Status != OK {
		t.Fatal("lost the difference between the histories", x, y)
	}
	if _, ok := a.Extend(); ok {
		t.Fatal("cannot distinguish the two histories at this cut")
	}
}
