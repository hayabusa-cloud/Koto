// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package handoff

import (
	"slices"
	"testing"
)

// Keep every reachable combination of live occurrences, independently of
// the generated tables. A report may pay from any one matching class.
type stock [3]int

func TestPrefixes(t *testing.T) {
	reports := []int{3, 6, 1, 2, 4}
	var visit func(Monitor, []stock, int)
	checked := 0
	visit = func(m Monitor, states []stock, depth int) {
		checked++
		o := m.Observe()
		if len(states) == 0 {
			if o.Status != Impossible || m.Step(Send(0)) != m {
				t.Fatal("accepted impossible retirement", o)
			}
			return
		}
		want := states[0]
		if o.Status != OK || o.Remaining != uint64(want[0]+want[1]+want[2]) {
			t.Fatal(o, states)
		}
		for i := range want {
			present := slices.ContainsFunc(states, func(s stock) bool { return s[i] > 0 })
			if o.MayArrive(i) != present {
				t.Fatalf("class %d in %v, got %v", i, states, o)
			}
		}
		if depth == 0 {
			return
		}
		for i := range want {
			next := slices.Clone(states)
			for j := range next {
				next[j][i]++
			}
			visit(m.Step(Send(i)), next, depth-1)
		}
		for r, mask := range reports {
			var next []stock
			for _, s := range states {
				for i, n := range s {
					if n > 0 && mask&(1<<i) != 0 {
						q := s
						q[i]--
						if !slices.Contains(next, q) {
							next = append(next, q)
						}
					}
				}
			}
			visit(m.Step(Retire(r)), next, depth-1)
		}
	}
	visit(Monitor{}, []stock{{}}, 7)
	visit(AtCut(), []stock{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}, 5)
	t.Logf("checked %d prefixes", checked)
}

// Compare every row, including rows that only a later event would expose.
func checkRuns[M interface {
	comparable
	Step(Event) M
	StepN(Event, uint64) M
}](t *testing.T, start M, reports int) {
	t.Helper()
	for _, e := range []Event{Send(0), Send(1), Send(0), Send(2), Send(3), Send(4), Retire(0), Retire(5)} {
		start = start.Step(e)
		check := func(action Event) {
			want := start
			for n := range uint64(6) {
				if got := start.StepN(action, n); got != want {
					t.Fatalf("after %v, %d copies of %v gave %v, want %v", e, n, action, got, want)
				}
				want = want.Step(action)
			}
		}
		for i := range 5 {
			check(Send(i))
		}
		for i := range reports {
			check(Retire(i))
		}
	}
}

func TestStepN(t *testing.T) {
	checkRuns(t, AtCut(), 6)
	checkRuns(t, ExtendedAtCut(), 9)

	// The two reports overlap at 1. Only the final state is compared.
	m := Monitor{}.StepN(Send(0), 2).StepN(Send(1), 2).Step(Send(2))
	a, b := Retire(0), Retire(1)
	mixed := m.Step(a).Step(b).Step(a).Step(b)
	grouped := m.StepN(b, 2).StepN(a, 2)
	if grouped != mixed || grouped.Observe().Status != OK || grouped.Observe().Remaining != 1 {
		t.Fatal("regrouping changed the possible survivors", mixed, grouped)
	}
	if n := testing.AllocsPerRun(100, func() {
		if m.StepN(b, 2).StepN(a, 2) != mixed {
			t.Fatal("unexpected batch result")
		}
	}); n != 0 {
		t.Fatal("counted reports allocated", n)
	}
}

func TestBoundary(t *testing.T) {
	m := AtCut()
	fresh := Monitor{}.Step(Send(0)).Step(Send(1)).Step(Send(2)).Step(Retire(0)).Step(Retire(1))
	if m != fresh || m.Observe().MayArrive(-1) || m.Observe().MayArrive(3) {
		t.Fatal("checkpoint", m, fresh)
	}
	for _, e := range []Event{{}, Send(-1), Send(5), Retire(-1), Retire(6)} {
		q := m.Step(e)
		if m.StepN(e, 0) != m || m.StepN(e, 2) != q {
			t.Fatal("unsupported event count", e)
		}
		if q.Observe().Status != Unsupported || q.Observe().Covered() || q.Step(Send(0)) != q {
			t.Fatal(e, q)
		}
	}
	const max = ^uint64(0)
	limit := Monitor{}.StepN(Send(0), max)
	if limit.Observe().Remaining != max || limit.StepN(Retire(0), max) != (Monitor{}) {
		t.Fatal("full word batch did not round trip")
	}
	// One reply is outside {0,1}. Even a total of max cannot cover max
	// receipts from this group. On the exact boundary only 2 can remain.
	one := Monitor{}.Step(Send(2))
	mixed := one.StepN(Send(0), max-1)
	if mixed.StepN(Retire(0), max-1) != one || mixed.StepN(Retire(0), max).Observe().Status != Impossible {
		t.Fatal("retirement crossed the available count")
	}
	if q := one.StepN(Send(0), max); q.Observe().Status != Overflow || q.StepN(Retire(0), max) != q {
		t.Fatal("batch counter wrapped")
	}
	if q := limit.Step(Send(1)); q.Observe().Status != Overflow || q.Step(Retire(0)) != q {
		t.Fatal("counter wrapped")
	}
	if q := limit.Step(Retire(0)).Step(Send(0)); q != limit {
		t.Fatal("cannot free the last slot")
	}
	if n := testing.AllocsPerRun(100, func() {
		q := m.Step(Send(1)).Step(Retire(3))
		if q.Observe() != m.Observe() {
			t.Fatal("new issue and exact retirement changed the possibilities")
		}
	}); n != 0 {
		t.Fatal("step and observe allocated", n)
	}
}

func TestExtension(t *testing.T) {
	m := AtCut()
	v, ok := m.Extend()
	if !ok || v != ExtendedAtCut() || v.Observe() != m.Observe() {
		t.Fatal("converted checkpoint differs from replay", v)
	}
	if _, ok := m.Step(Retire(6)).Extend(); ok {
		t.Fatal("used an additional report before conversion")
	}
	if failed, ok := m.Step(Retire(5)).Extend(); ok || failed.Observe().Status != Impossible {
		t.Fatal("revived an impossible prefix")
	}

	// Both old states have two possible classes and two replies. Only
	// the second history could have two copies of class 3 remaining.
	a := m.Step(Send(3)).Step(Send(4))
	b := a.Step(Send(3)).Step(Retire(5))
	if a != b {
		t.Fatal("the old table should forget which class was repeated")
	}
	aa := v.Step(Send(3)).Step(Send(4))
	bb := aa.Step(Send(3)).Step(Retire(5))
	twice := func(x Extended) Status {
		return x.Step(Retire(6)).Step(Retire(6)).Observe().Status
	}
	if twice(aa) != Impossible || twice(bb) != OK {
		t.Fatal("the new reports must distinguish the two prefixes")
	}
	for _, old := range []Monitor{a, b} {
		if denied, ok := old.Extend(); ok || denied.Observe().Status != Unsupported {
			t.Fatal("guessed a missing count")
		}
		next, ok := old.Step(Retire(5)).Extend()
		if !ok || next != aa.Step(Retire(5)) || next != bb.Step(Retire(5)) {
			t.Fatal("did not recover after a broad receipt", next)
		}
		if next.Observe().Covered() || !next.Step(Retire(7)).Observe().Covered() {
			t.Fatal("lost the pending decoder obligation")
		}
	}
	if n := testing.AllocsPerRun(100, func() {
		u, ok := a.Step(Retire(5)).Extend()
		if !ok || u.Step(Retire(8)) != aa.Step(Retire(5)).Step(Retire(8)) {
			t.Fatal("joint report after conversion")
		}
	}); n != 0 {
		t.Fatal("conversion allocated", n)
	}
}

func TestAbsentClass(t *testing.T) {
	// Every stored row has at least two replies. No count alone proves
	// the new singleton row for class 4 empty, but the root bits do.
	var old Monitor
	var full Extended
	for _, i := range []int{0, 0, 1, 1, 2, 2, 3, 3} {
		old = old.Step(Send(i))
		full = full.Step(Send(i))
	}
	if got, ok := old.Extend(); !ok || got != full {
		t.Fatal("failed to reconstruct a class with no possible live reply", got, full)
	}
}

func TestDisjointCounts(t *testing.T) {
	// No stored row is {0, 2}. Two singletons force its count to be
	// at least two. With two copies of 1, the outside count matters too.
	m := Monitor{}.Step(Send(0)).Step(Send(2)).Step(Send(1))
	for _, old := range []Monitor{m, m.Step(Send(1))} {
		want := cell{count: 2, bits: pending{0b101}}
		if got, ok := old.recover(want.bits, &rowOrder{}); !ok || got != want {
			t.Fatal("missed disjoint evidence", got, ok)
		}
	}
	// Counting both a row and its subset would invent a fourth reply.
	m = m.Step(Send(3))
	if got, ok := m.recover(pending{0b111}, &rowOrder{}); !ok || got.count != 3 {
		t.Fatal("counted overlapping supports twice", got, ok)
	}
}

func TestExtensionPrefixes(t *testing.T) {
	// Compare the whole converted table with a monitor that has always
	// tracked the expanded menu at every prefix of the old event streams.
	var visit func(Monitor, Extended, int)
	accepted, refused := 0, 0
	visit = func(m Monitor, full Extended, depth int) {
		if m.Observe() != full.Observe() {
			t.Fatal("old and new menus disagree on original events", m, full)
		}
		got, ok := m.Extend()
		if m.Observe().Status != OK {
			if ok {
				t.Fatal("converted failed monitor")
			}
			return
		}
		if ok {
			accepted++
			if got != full {
				t.Fatal("conversion differs from replay", got, full)
			}
		} else {
			if m.Observe().Remaining <= 1 {
				t.Fatal("refused with at most one reply outstanding", m)
			}
			refused++
		}
		if depth == 0 {
			return
		}
		for i := range 5 {
			visit(m.Step(Send(i)), full.Step(Send(i)), depth-1)
		}
		for i := range 6 {
			visit(m.Step(Retire(i)), full.Step(Retire(i)), depth-1)
		}
	}
	visit(Monitor{}, Extended{}, 5)
	visit(AtCut(), ExtendedAtCut(), 5)
	if accepted == 0 || refused == 0 {
		t.Fatal("missing conversion outcome")
	}
	t.Logf("%d converted, %d refused", accepted, refused)
}

func TestReceiverReuse(t *testing.T) {
	// Class 3 repeats the turn and number of 1. Class 4 repeats only
	// the number of 2. A single ambiguous receipt cannot rule out 4.
	m := AtCut()
	if !m.Observe().Covered() || !m.Step(Send(3)).Observe().Covered() {
		t.Fatal("equivalent entry lost coverage")
	}
	changed := m.Step(Send(4))
	if changed.Observe().Covered() || !changed.Step(Retire(5)).Observe().Covered() {
		t.Fatal("turn and number must both agree")
	}
	both := changed.Step(Send(3)).Step(Retire(5))
	if both.Observe().Covered() || !both.Step(Retire(5)).Observe().Covered() {
		t.Fatal("ambiguous retirement gave up a row too early")
	}
}
