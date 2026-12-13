// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
)

func TestPoolSharedComparison(t *testing.T) {
	const path = "../../examples/relay/finals/"
	r, proof, err := link.PreparePool(t.Context(), path+"link.json", path+"pause.json")
	if err != nil {
		t.Fatal(err)
	}
	if r.Threshold != nil || r.Obstruction == nil || *r.Obstruction != 27 || len(r.Cuts) != 64 {
		t.Fatal("expected a local obstruction in Finals")
	}
	for _, part := range []string{
		`the queue from "Pair" to "Board" holds fewer than 2 bits`,
		`If yes, allow "Trio" at phase 1 and next depth 1`,
		`If no, allow "Clock" at phase 0 and next depth 1`,
	} {
		if !strings.Contains(r.LocalHint(), part) {
			t.Fatal(r.LocalHint())
		}
	}
	// Pair can send a second mark before the host installs the rule.
	// Trio and Clock keep their phases and next depths, but the only
	// optimal player switches. Both players need the comparison.
	for _, tc := range []struct{ at, next, left int }{{27, 3, 5}, {38, 2, 2}} {
		s := r.Cuts[tc.at]
		if s.Remaining == nil || *s.Remaining != tc.left || !slices.Equal(s.Phase[2:], []int{0, 1}) ||
			!slices.Equal(s.Depth[1:], []int{1, 0, 1}) || (s.Depth[0] < 2) != (tc.next == 3) {
			t.Fatal(tc.at, s)
		}
		for i := 1; i <= 3; i++ {
			if s.Moves[i] == nil || s.Moves[i].Optimal != (i == tc.next) {
				t.Fatal(tc.at, i, s.Moves[i])
			}
		}
	}
	if r.Cuts[27].Moves[1].Next != 38 {
		t.Fatal("wrong successor for Pair")
	}
	replayFIFO(t, proof)
	rejectPoolEdit(t, proof, "[(3,1,1)] [(2,0,1)]", "[(3,1,1)] []")
	rejectPoolEdit(t, proof, "def sharedRoute : Route := (1,0)", "def sharedRoute : Route := (3,0)")
}

// A policy installed during Board's pause must work even after a
// move it would have refused. Identical phases can force different players.
func TestPoolQueueSum(t *testing.T) {
	const path = "../../examples/relay/finals/"
	r, proof, err := link.PreparePool(t.Context(), path+"link.json", path+"seven.json")
	if err != nil {
		t.Fatal(err)
	}
	if r.Threshold != nil || r.Obstruction == nil || len(r.Cuts) != 104 ||
		r.Cuts[0].Remaining == nil || *r.Cuts[0].Remaining != 11 {
		t.Fatal("expected a local obstruction at seven slots")
	}
	for _, part := range []string{
		"the exact depth of any fixed queue or the exact spare count",
		`from "Pair" to "Board" and from "Clock" to "Trio" together hold fewer than 4 bits`,
		`If yes, allow "Trio" at phase 1 and next depth 1`,
		`If no, allow "Clock" at phase 0 and next depth 1`,
		`If no, allow "Pair" at phase 0 and next depth 2`,
	} {
		if !strings.Contains(r.LocalHint(), part) {
			t.Fatal(r.LocalHint())
		}
	}

	// Replay the diagnostic independently. Identify the next queue
	// by its change on each edge, even at cuts outside controlled play.
	for at, s := range r.Cuts {
		low := s.Depth[0]+s.Depth[1] < 4
		covered := false
		for i, m := range s.Moves {
			if m == nil {
				continue
			}
			for j, d := range s.Depth {
				if r.Cuts[m.Next].Depth[j] == d {
					continue
				}
				k := link.PoolKey{Actor: i, Phase: s.Phase[i], Depth: d}
				allow := !slices.Contains(r.Withhold, k)
				if low {
					allow = allow || k == (link.PoolKey{Actor: 3, Phase: 1, Depth: 1})
				} else {
					allow = allow || k == (link.PoolKey{Actor: 2, Phase: 0, Depth: 1}) || k == (link.PoolKey{Actor: 1, Phase: 0, Depth: 2})
				}
				if allow && !m.Optimal {
					t.Fatal("losing permission", at, k)
				}
				covered = covered || allow
			}
		}
		if covered != (s.Remaining == nil || *s.Remaining != 0) {
			t.Fatal("wrong coverage", at)
		}
	}
	replayFIFO(t, proof)
	// The spare count at cut 39 differs from that at cut 54.
	// A losing move without agreement on the reading proves nothing.
	rejectPoolEdit(t, proof, "(none,54,[57])", "(none,54,[39])")
}

func TestPoolQueueSumLimits(t *testing.T) {
	const path = "../../examples/relay/finals/link.json"
	dir := t.TempDir()
	budget := savePoolFile(t, dir, "pause.json",
		`{"format":"koto/pool/1","slots":8,"paused":["Board"]}`)
	r, _, err := link.PreparePool(t.Context(), path, budget)
	if err != nil {
		t.Fatal(err)
	}
	if r.Threshold != nil || r.Obstruction == nil || r.LocalHint() != "" {
		t.Fatal("unexpected admission at eight slots", r.LocalHint())
	}

	// All single thresholds fail here, but the exact depth of Trio's
	// queue to Board still suffices. Do not claim two inputs are necessary.
	budget = savePoolFile(t, dir, "later.json", `{"format":"koto/pool/1","slots":9,"paused":["Board"],
		"history":["Pair","Clock","Clock","Pair","Pair","Clock","Clock","Trio","Trio"]}`)
	r, proof, err := link.PreparePool(t.Context(), path, budget)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(r.LocalHint(), `from "Clock" to "Pair" and from "Trio" to "Board" together hold fewer than 4 bits`) ||
		strings.Contains(r.LocalHint(), "One more reading is insufficient") || strings.Contains(proof, "requiresTwo") {
		t.Fatal("unexpected claim after a committed prefix", r.LocalHint())
	}
	replayFIFO(t, proof)
}
