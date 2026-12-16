// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package handoff

import "testing"

// Both menus allow a receipt for {0,1}. One also knows {1}'s
// minimum. Neither determines {0}'s minimum by subtraction.
func TestCrossing(t *testing.T) {
	a := AtCut()
	b := Monitor{}.Step(Send(0)).Step(Send(1)).Step(Send(0)).Step(Send(1)).Step(Retire(1)).Step(Retire(1))
	if a != b || a.Observe().Status != OK {
		t.Fatal("expected identical valid old tables", a, b)
	}
	x := ExtendedAtCut()
	y := Extended{}.Step(Send(0)).Step(Send(1)).Step(Send(0)).Step(Send(1)).Step(Retire(1)).Step(Retire(1))
	// After the first history at most one class 1 reply remains.
	// The second history admits two of them.
	if x.Step(Retire(2)).Step(Retire(2)).Observe().Status != Impossible ||
		y.Step(Retire(2)).Step(Retire(2)).Observe().Status != OK {
		t.Fatal("expected a distinguishing receipt sequence", x, y)
	}
	if _, ok := a.Extend(); ok {
		t.Fatal("subtracted across an old report")
	}
	if v, ok := a.Step(Retire(1)).Extend(); !ok || v != x.Step(Retire(1)) {
		t.Fatal("retry after one more receipt", v)
	}
}
