// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package resize_test

import (
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/lobby/testdata/resize"
	"code.hybscloud.com/tempo"
)

type endpoint interface {
	Step(*resize.Host) (uint64, bool, error)
}

type lineup func() [2]endpoint

// Each participant observes only its own successful steps.
type count struct{ role, turns int }

func (c count) Observe() int { return c.turns }
func (c count) Step(role int) count {
	if c.role == role {
		c.turns++
	}
	return c
}

type report = [2]int

type verdict struct{ grow, retire bool }

func (v verdict) and(w verdict) verdict {
	return verdict{v.grow && w.grow, v.retire && w.retire}
}

// A report permits a change only if every history producing it does.
type decisions map[report]verdict

func (d decisions) record(x report, safe verdict) {
	if prior, seen := d[x]; seen {
		safe = prior.and(safe)
	}
	d[x] = safe
}

type samples struct {
	snapshot, playerFirst, moderatorFirst, independent decisions
}

// Enumerate actual pairs of sample times on one history, including
// ties and a delay between the second sample and the decision.
func (s samples) record(history []report, safe verdict) {
	for a, player := range history {
		for b, moderator := range history {
			x := report{player[0], moderator[1]}
			s.independent.record(x, safe)
			if a <= b {
				s.playerFirst.record(x, safe)
			}
			if b <= a {
				s.moderatorFirst.record(x, safe)
			}
		}
	}
}

// Explore all successful prefixes. A full queue matters for growth
// exactly when some continuation finds a blocked sender. Retirement
// requires an empty slot now and in every continuation. Replaying a
// prefix on fresh endpoints keeps every running machine single-use.
func explore(t *testing.T, start lineup) samples {
	results := samples{decisions{}, decisions{}, decisions{}, decisions{}}
	var visit func([]int, []report) verdict
	visit = func(prefix []int, history []report) verdict {
		safe := verdict{grow: true, retire: true}
		var x report
		for actor := range 2 {
			pair, hosts := start(), resize.NewPair()
			positions := tempo.Both(count{role: 0}, count{role: 1})
			var done [2]bool
			for _, i := range prefix {
				_, finished, err := pair[i].Step(hosts[i])
				if err != nil || finished != hosts[i].Finished() {
					t.Fatalf("replay %v, role %d, done %v, err %v", prefix, i, finished, err)
				}
				done[i] = finished
				positions = positions.Step(i)
			}
			at := positions.Observe()
			x = report{at.Left, at.Right}
			if hosts[actor].Occupied() {
				safe.retire = false
			}
			if done[actor] {
				continue
			}
			moved, _, err := pair[actor].Step(hosts[actor])
			switch err {
			case nil:
				safe = safe.and(visit(append(prefix, actor), append(history, x)))
			case iox.ErrWouldBlock:
				if moved != 0 {
					t.Fatal("blocked attempt committed a payload")
				}
				if actor == 0 {
					safe.grow = false
				}
			default:
				t.Fatalf("step %v, role %d, err %v", x, actor, err)
			}
		}
		if prior, ok := results.snapshot[x]; ok && prior != safe {
			t.Fatalf("decision depends on interleaving at %v", x)
		}
		results.snapshot[x] = safe
		results.record(append(history, x), safe)
		return safe
	}
	visit(nil, nil)
	return results
}

func TestSharedGuard(t *testing.T) {
	a := explore(t, func() [2]endpoint { return [2]endpoint{new(resize.PlayerEarly), new(resize.ModeratorLate)} })
	b := explore(t, func() [2]endpoint { return [2]endpoint{new(resize.PlayerLate), new(resize.ModeratorEarly)} })
	c := explore(t, func() [2]endpoint { return [2]endpoint{new(resize.PlayerLate), new(resize.ModeratorLate)} })
	t.Run("delayed", func(t *testing.T) { checkReads(t, a, b, c) })
	common := 0
	for x := range a.snapshot {
		if _, ok := b.snapshot[x]; ok {
			common++
		}
	}
	if len(a.snapshot) != 13 || len(b.snapshot) != 14 || len(c.snapshot) != 16 || common != 9 {
		t.Fatalf("reports %d, %d, %d, shared %d", len(a.snapshot), len(b.snapshot), len(c.snapshot), common)
	}
	for _, reports := range []decisions{a.snapshot, b.snapshot} {
		for x, want := range reports {
			if got := resize.CanGrow(x); got != want.grow {
				t.Fatalf("report %v, got %v, want %v", x, got, want.grow)
			}
		}
	}
	x := report{1, 1}
	canB, inB := b.snapshot[x]
	canC, inC := c.snapshot[x]
	if !inB || !inC || canB.grow || !canC.grow {
		t.Fatalf("expected opposite decisions at %v", x)
	}
	t.Logf("%d and %d snapshots, %d in common, third order conflicts at %v", len(a.snapshot), len(b.snapshot), common, x)
}

func checkReads(t *testing.T, a, b, c samples) {
	t.Helper()
	for i, got := range [...]samples{a, b, c} {
		want := predictions[i]
		check := func(order string, replay, model decisions) {
			t.Helper()
			for x, expected := range model {
				if actual, seen := replay[x]; !seen || actual != expected {
					t.Fatalf("version %c, %s at %v, seen %v, replay %+v, Lean %+v",
						'A'+i, order, x, seen, actual, expected)
				}
			}
			if len(replay) != len(model) {
				t.Fatalf("version %c, %s, replay has %d reports, Lean has %d",
					'A'+i, order, len(replay), len(model))
			}
		}
		check("independent", got.independent, want.independent)
		check("player first", got.playerFirst, want.playerFirst)
		check("moderator first", got.moderatorFirst, want.moderatorFirst)
		t.Logf("version %c, independent %d, player first %d, moderator first %d",
			'A'+i, len(got.independent), len(got.playerFirst), len(got.moderatorFirst))
	}
	// The moderator publishes before the host chooses a width.
	symbols := make(map[resize.Progress]bool)
	for _, s := range []samples{a, c} {
		for x, want := range s.playerFirst {
			message := resize.ModeratorReport(x[1])
			symbols[message] = true
			for _, width := range [...]uint{0, 1, 2, ^uint(0)} {
				allow := width == 1 || (width == 0 && want.retire) || (width > 1 && want.grow)
				if message.Allows(width) != allow {
					t.Fatalf("player sampled first at %v, width %d, want %v", x, width, allow)
				}
			}
		}
	}
	if len(symbols) != 3 {
		t.Fatalf("sent %d distinct reports, want 3", len(symbols))
	}

	// In C, the second send requires a receive after the moderator's
	// sample. In A the second player step can leave the queue full.
	x := report{2, 0}
	inA, seenA := a.moderatorFirst[x]
	inC, seenC := c.moderatorFirst[x]
	if !seenA || !seenC || inA.grow || !inC.grow {
		t.Fatalf("expected opposite answers with the moderator sampled first at %v", x)
	}
	if _, possible := c.playerFirst[x]; possible {
		t.Fatalf("version C cannot produce %v with the player sampled first", x)
	}
}
