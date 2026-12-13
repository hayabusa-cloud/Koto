// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"slices"
	"testing"
)

// Ask each plan about each publication after every notice except one.
// A route is necessary exactly when the missing notice changes an answer.
func checkNoticeRoutes(t *testing.T, batch, visible []discoveryEvent, family []Handoff, routes []NoticeRoute) {
	t.Helper()
	var want []NoticeRoute
	for _, u := range batch {
		if slices.Contains(visible, u) {
			continue
		}
		heard := slices.DeleteFunc(slices.Clone(batch), func(e discoveryEvent) bool { return e == u })
		var targets []discoveryEvent
		for _, z := range batch {
			if slices.Contains(visible, z) {
				continue
			}
			for _, g := range family {
				if slices.Contains(g.Hold, z) && slices.ContainsFunc(g.WaitFor, func(e discoveryEvent) bool {
					return !slices.Contains(heard, e)
				}) {
					targets = append(targets, z)
					break
				}
			}
		}
		if len(targets) != 0 {
			want = append(want, NoticeRoute{Withdrawal: u, Publications: targets})
		}
	}
	if !slices.EqualFunc(routes, want, func(a, b NoticeRoute) bool {
		return a.Withdrawal == b.Withdrawal && slices.Equal(a.Publications, b.Publications)
	}) {
		t.Fatalf("visible %v plans %v: got routes %v, want %v", visible, family, routes, want)
	}
}

// Try each rule directly on each step and assign actual provider positions.
// The last departure publishes a spare. Misclassifying it as a withdrawal
// would allow the spare to take the distinguished client.
func TestRolloutAgainstOrders(t *testing.T) {
	p := discoveryPolicy{
		Request: "root", Accepts: []string{"a"},
		Kinds: []offerKind{
			{"a", []string{"b", "d"}, "retire"}, {"b", []string{"c"}, "retire"},
			{"c", []string{"home"}, "retire"}, {"d", nil, "spare"},
		},
		Events: []discoveryEvent{{"join", "A", 1, "a"}, {"join", "B", 1, "b"}, {"join", "D", 1, "d"}},
		Handoff: []discoveryEvent{{"leave", "A", 1, ""}, {"leave", "B", 1, ""},
			{"join", "C", 1, "c"}, {"leave", "D", 1, ""}},
	}
	kinds, err := p.index("home")
	if err != nil {
		t.Fatal(err)
	}
	book, err := p.replay(kinds)
	if err != nil {
		t.Fatal(err)
	}
	batch, err := p.handoff("home", kinds, book)
	if err != nil {
		t.Fatal(err)
	}
	subset := func(events []discoveryEvent, mask int) []discoveryEvent {
		out := []discoveryEvent{}
		for i, e := range events {
			if mask&(1<<i) != 0 {
				out = append(out, e)
			}
		}
		return out
	}
	var gates []Handoff
	for mask := range 16 {
		gates = append(gates, Handoff{WaitFor: subset(p.Handoff[:2], mask), Hold: subset(p.Handoff[2:], mask>>2)})
	}
	var cases, unsafe, orders int
	for mask := range 16 {
		visible := subset(p.Handoff, mask)
		if _, err := batch.checkOrder(p.Handoff, visible); err != nil {
			continue
		}
		q := p
		q.Events = slices.Concat(p.Events, visible)
		for i, a := range gates {
			for _, b := range gates[i:] {
				family := []Handoff{a, b}
				log := rolloutLog{appliedLog: appliedLog{Events: visible}, Plans: family, Commits: []discoveryEvent{}}
				r, err := q.rollout("home", kinds, batch, log)
				if err != nil {
					t.Fatal(err)
				}
				cases++
				if r.Compatible {
					checkNoticeRoutes(t, p.Handoff, visible, family, r.Routes)
				}
				var conflict bool
				var witnessed bool
				var explore func([]discoveryEvent)
				explore = func(more []discoveryEvent) {
					orders++
					active := q
					active.Events = slices.Concat(q.Events, more)
					book, err := active.replay(kinds)
					if err != nil {
						t.Fatal(err)
					}
					if alternateExists(p, kinds, roster(book)) {
						conflict = true
						if r.Conflict != nil && slices.Equal(more, r.Conflict.Events) && slices.Equal(roster(book), r.Conflict.Roster) {
							witnessed = true
						}
					}
					done := slices.Concat(visible, more)
					for _, e := range p.Handoff {
						if slices.Contains(done, e) {
							continue
						}
						allowed := slices.ContainsFunc(family, func(g Handoff) bool {
							return !slices.Contains(g.Hold, e) || !slices.ContainsFunc(g.WaitFor, func(x discoveryEvent) bool {
								return !slices.Contains(done, x)
							})
						})
						if r.Compatible {
							release := slices.ContainsFunc(r.Guard.WaitForAny, func(need []discoveryEvent) bool {
								return !slices.ContainsFunc(need, func(x discoveryEvent) bool { return !slices.Contains(more, x) })
							})
							if allowed != (!slices.Contains(r.Guard.Hold, e) || release) ||
								(len(more) == 0 && allowed != slices.Contains(r.Enabled, e)) {
								t.Fatalf("wrong permission at %v for %v with %v", done, e, family)
							}
						}
						if allowed {
							explore(append(more, e))
						}
					}
				}
				explore(nil)
				if conflict {
					unsafe++
				}
				if r.Compatible == conflict || conflict != witnessed || !r.Compatible && (r.Enabled != nil || r.Guard != nil || r.Routes != nil) {
					t.Fatalf("visible %v plans %v conflict %t, witnessed %t, got %+v", visible, family, conflict, witnessed, r)
				}
			}
		}
	}
	if unsafe == 0 || unsafe == cases {
		t.Fatal("expected both decisions")
	}
	t.Logf("%d families at installed prefixes, %d authorized histories, %d incompatible", cases, orders, unsafe)
}

// The remaining chain a → u → v → w → f is broken by every pair
// of plans. Switching among all three can complete it before f leaves.
func TestRolloutThreePlans(t *testing.T) {
	p := discoveryPolicy{Request: "root", Accepts: []string{"a", "x", "y"}}
	for _, row := range [][]string{
		{"x", "b"}, {"y", "c"}, {"d", "home"}, {"e", "home"}, {"f", "home"},
		{"a", "u"}, {"b", "v"}, {"c", "w"}, {"u", "d", "v"}, {"v", "e", "w"}, {"w", "f"},
	} {
		p.Kinds = append(p.Kinds, offerKind{row[0], row[1:], "retire"})
	}
	var log rolloutLog
	for i, k := range p.Kinds {
		join := discoveryEvent{"join", k.Name, 1, k.Name}
		if i < 5 {
			p.Events = append(p.Events, join)
			p.Handoff = append(p.Handoff, discoveryEvent{"leave", k.Name, 1, ""})
		} else {
			p.Handoff = append(p.Handoff, join)
		}
	}
	kinds, err := p.index("home")
	if err != nil {
		t.Fatal(err)
	}
	book, err := p.replay(kinds)
	if err != nil {
		t.Fatal(err)
	}
	batch, err := p.handoff("home", kinds, book)
	if err != nil {
		t.Fatal(err)
	}
	log.Events, log.Commits = p.Handoff[:4], []discoveryEvent{}
	if _, err := batch.checkOrder(p.Handoff, log.Events); err != nil {
		t.Fatal(err)
	}
	p.Events = append(p.Events, log.Events...)
	pub := p.Handoff[5:]
	for _, indices := range [][3]int{{0, 4, 5}, {3, 1, 5}, {3, 4, 2}} {
		log.Plans = append(log.Plans, Handoff{WaitFor: p.Handoff[2:5], Hold: []discoveryEvent{
			pub[indices[0]], pub[indices[1]], pub[indices[2]],
		}})
	}
	for i := range log.Plans {
		pair := log
		pair.Plans = slices.Delete(slices.Clone(log.Plans), i, i+1)
		r, err := p.rollout("home", kinds, batch, pair)
		if err != nil || !r.Compatible || len(r.Guard.WaitForAny) != 1 || !slices.Equal(r.Guard.WaitForAny[0], p.Handoff[4:5]) {
			t.Fatalf("excluding %d: %+v, %v", i, r, err)
		}
		checkNoticeRoutes(t, p.Handoff, pair.Events, pair.Plans, r.Routes)
		// Remove a publication held by just one plan, then the only remaining wait.
		pair.Commits = []discoveryEvent{pub[(i+1)%3]}
		r, err = p.rollout("home", kinds, batch, pair)
		if err != nil {
			t.Fatal(err)
		}
		checkNoticeRoutes(t, p.Handoff, slices.Concat(pair.Events, pair.Commits), pair.Plans, r.Routes)
		pair.Commits = append(pair.Commits, p.Handoff[4])
		r, err = p.rollout("home", kinds, batch, pair)
		if err != nil || !r.Compatible || len(r.Routes) != 0 {
			t.Fatalf("after f leaves: %+v, %v", r, err)
		}
	}
	r, err := p.rollout("home", kinds, batch, log)
	if err != nil || r.Compatible || r.Conflict == nil || !slices.Equal(r.Conflict.Events, pub) || r.Conflict.Alternative.First != "a" {
		t.Fatalf("expected a permitted competing assignment via a: %+v, %v", r, err)
	}
}
