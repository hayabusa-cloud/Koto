// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"math/bits"
	"testing"

	"code.hybscloud.com/sess"
)

// The session binds the original sender and report. The new owner can
// ask about any projection of the same batch, even part of an old group.
type recheckTable struct {
	domain         uint64
	groups, labels []uint64
	atLeast        [][]uint64
}

func (s replySender) index(t *testing.T) recheckTable {
	t.Helper()
	r := recheckTable{groups: s.masks, labels: s.table.labelMasks(t)}
	for i, mask := range s.masks {
		r.domain |= mask
		r.atLeast = append(r.atLeast, s.table.thresholds(i))
	}
	return r
}

type answer byte

const (
	impossible answer = iota
	canReuse
	stale
	ask
)

// Event masks use proposal order. Keys belong to the old table.
// The second result is the least set to request after crediting cut.
func (r recheckTable) classify(label byte, row uint64, view, cut waiting) (answer, uint64) {
	if int(label) >= len(r.labels) {
		return impossible, 0
	}
	visible := row &^ view.missing
	required := visible & cut.missing
	upper := r.domain &^ (row & view.missing)
	keys := r.labels[label]
	covers := keys
	for i, g := range r.groups {
		keys &^= r.atLeast[i][bits.OnesCount64(g&upper)+1]
		covers &= r.atLeast[i][bits.OnesCount64(g&required)]
	}
	if keys == 0 {
		return impossible, 0
	}

	// A non-full feasible digit can omit any one permitted event
	// in the group. It need not be able to omit them all at once.
	need := required &^ r.domain
	for i, g := range r.groups {
		if keys&^r.atLeast[i][bits.OnesCount64(g&upper)] != 0 {
			need |= required & g
		}
	}
	switch {
	case keys&covers == 0 || required&^r.domain != 0:
		return stale, need
	case need == 0:
		return canReuse, 0
	default:
		return ask, need
	}
}

// Compare with every possible report using the new room's actual
// permissions. In these two families each plan waits for one event,
// so that any missing relevant event changes an answer immediately.
func TestRecheck(t *testing.T) {
	var totals [4]int
	for _, source := range []string{"shared", "irregular", "iris", "lily", "all", "partial"} {
		old := readJSON[decision](t, source+"-rollout.json", "")
		b := readJSON[batch](t, "shared.json", old.Digest).Handoff
		s := old.Applied.Rollout.Receipts.sender(t, b[:5])
		index := s.index(t)
		empty := withTable(t, b[:5], nil)
		var views [32]waiting
		byLabel := make([][]int, len(index.labels)+1)
		for i := range views {
			w := empty
			for j, e := range b[:5] {
				if i&(1<<j) != 0 {
					w = w.Step(e).Step(e)
				}
			}
			views[i] = w
			if uint64(i)&^index.domain != 0 {
				continue
			}
			m := s.label(w)
			byLabel[m] = append(byLabel[m], i)
		}
		for _, name := range []string{"shared", "irregular"} {
			newer := readJSON[decision](t, name+"-rollout.json", "")
			log := readJSON[rollout](t, name+"-plans.json", newer.Applied.Log)
			if newer.Digest != old.Digest {
				t.Fatal("changed batch")
			}
			for _, z := range b[5:] {
				room := publisher(t, newer.Applied.Rollout.Routes, log, z)
				row := withTable(t, b[:5], [][]change{room.need}).masks[0]
				var states [32]waiting
				for i := range states {
					p := room
					for j, e := range b[:5] {
						if i&(1<<j) != 0 {
							p = p.Step(e)
						}
					}
					states[i] = p
				}
				for v, visible := range states {
					if uint64(v)&^row != 0 {
						continue
					}
					for cut := v; ; cut = (cut - 1) & v {
						for m, reports := range byLabel {
							got, need := index.classify(byte(m), row, views[v], views[cut])
							var union uint64
							var yes, no bool
							for _, a := range reports {
								if visible.missing&^states[a].missing != 0 {
									continue
								}
								merged := states[a].merge(states[cut].missing)
								same := true
								for j := range log.Plans {
									if merged.permits(j) != visible.permits(j) {
										same = false
									}
								}
								yes, no = yes || same, no || !same
								union |= uint64(v &^ (a | cut))
								if (need&views[a].missing == 0) != same {
									t.Fatalf("%s to %s/%s: wrong confirmation for report %05b, visible %05b, credit %05b", source, name, z.ID, a, v, cut)
								}
							}
							want := impossible
							switch {
							case yes && no:
								want = ask
							case yes:
								want = canReuse
							case no:
								want = stale
							}
							if got != want || need != union {
								t.Fatalf("%s to %s/%s: label %d, visible %05b, credit %05b: got %d/%05b, want %d/%05b", source, name, z.ID, m, v, cut, got, need, want, union)
							}
							totals[got]++
						}
						if cut == 0 {
							break
						}
					}
				}
			}
		}
	}
	for i, n := range totals {
		if n == 0 {
			t.Fatalf("answer %d never exercised", i)
		}
	}
	t.Logf("Six senders, two plan families: %d impossible, %d ready, %d stale, %d ambiguous", totals[impossible], totals[canReuse], totals[stale], totals[ask])
}

// Iris and Fern used to reach exactly the same rooms. Only Iris
// reaches Court now. Either departure produces the same old label.
func TestRecheckMove(t *testing.T) {
	old := readJSON[decision](t, "shared-rollout.json", "")
	newer := readJSON[decision](t, "irregular-rollout.json", "")
	log := readJSON[rollout](t, "irregular-plans.json", newer.Applied.Log)
	b := readJSON[batch](t, "shared.json", old.Digest).Handoff
	if newer.Digest != old.Digest {
		t.Fatal("changed batch")
	}
	s := old.Applied.Rollout.Receipts.sender(t, b[:5])
	table := s.index(t)
	bay := publisher(t, newer.Applied.Rollout.Routes, log, b[6])
	court := publisher(t, newer.Applied.Rollout.Routes, log, b[7])
	base := withTable(t, b[:5], [][]change{court.need, bay.need})
	row, both := base.masks[0], base.masks[0]|base.masks[1]
	iris, fern := b[0], b[1]
	view := base.Step(iris)
	label := s.label(view)
	if s.label(base.Step(fern)) != label {
		t.Fatal("expected a shared label")
	}
	if n := testing.AllocsPerRun(1000, func() {
		got, need := table.classify(label, row, view, base)
		if got != ask || need != 1 {
			t.Fatal("Court must ask about Iris")
		}
	}); n != 0 {
		t.Fatalf("recheck allocated %g objects", n)
	}
	// Bay also knows Fern is still present. On the union of both
	// rows this rules out a report containing Fern.
	if ans, need := table.classify(label, both, view, base); ans != canReuse || need != 0 {
		t.Fatal("the joint observation suffices")
	}
	// Compare the native requests and answers with the original Lean sender.
	check := func(scope uint64, visible, cut waiting) [2]uint64 {
		a, need := table.classify(label, scope, visible, cut)
		return [2]uint64{uint64(a), need}
	}
	saveLog(t, "rechecks.json", [][2]uint64{
		check(row, view, base), check(both, view, base), check(row, view, view),
		check(both, base, base), check(row, view.Step(b[2]).Step(b[3]), base),
	})
	for _, event := range []change{iris, fern} {
		t.Run(event.ID, func(t *testing.T) {
			observer, roster := sess.New()
			defer advance(t, observer, sess.Close{})
			defer advance(t, roster, sess.Close{})
			report := base.Step(event)
			advance(t, observer, sess.Send[byte]{Value: s.label(report)})

			// Rebuild the candidate on the new row using its actual
			// observations. A label alone cannot supply that state.
			seat := newPublication(court)
			seat.record(iris)
			prior, next := seat.current, seat.prepare()
			*prior = prior.Step(iris)
			*next = next.Step(event)
			m := advance(t, roster, sess.Recv[byte]{})
			ans, need := table.classify(m, row, view, base)
			if ans != ask {
				t.Fatal("the delayed label must leave the departure ambiguous")
			}
			advance(t, roster, sess.Send[uint64]{Value: need})
			request := advance(t, observer, sess.Recv[uint64]{})
			advance(t, observer, sess.Send[bool]{Value: request&report.missing == 0})
			confirmed := advance(t, roster, sess.Recv[bool]{})
			if confirmed != (event == iris) {
				t.Fatal("wrong answer for the original report")
			}
			if !confirmed {
				// Credit the genuine notice and reconsider the same
				// label. No new report is needed.
				if fresh, left := table.classify(m, row, view, view); fresh != canReuse || left != 0 {
					t.Fatal("unused snapshot")
				}
				*next = next.merge(prior.missing)
			}
			if !seat.install(next) || seat.install(next) || seat.publish(prior, 0) ||
				seat.publish(next, 2) || !seat.publish(next, 0) || seat.publish(next, 0) {
				t.Fatal("Court must transfer once and retain its plan answers")
			}
			t.Logf("Court rechecked label %d, confirmed Iris = %t, published once", m, confirmed)
		})
	}
}
