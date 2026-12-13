// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

const gates = "../../examples/relay/gates.json"

func savePoolFile(t *testing.T, dir, name, data string) string {
	t.Helper()
	path := filepath.Join(dir, name)
	if err := os.WriteFile(path, []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
	return path
}

// Count completed sends and receives independently of the graph explorer.
// Ada signals directly then to Bo. Bo reports first and receives second.
// Cy has stopped reading. No cut can have more than slots bits in flight.
func countGates(slots int) (best, worst int) {
	var search func(int, int)
	worst = slots * 3
	search = func(a, b int) {
		direct, via, echo := (a+1)/2, a/2-b/2, (b+1)/2
		room := slots - max(1, direct) - max(1, via) - max(1, echo)
		ada := room > 0 || a%2 == 0 && direct == 0 || a%2 == 1 && via == 0
		bo := b%2 == 0 && (room > 0 || echo == 0) || b%2 == 1 && via > 0
		if !ada && !bo {
			best = max(best, a+b)
			worst = min(worst, a+b)
		}
		if ada {
			search(a+1, b)
		}
		if bo {
			search(a, b+1)
		}
	}
	search(0, 0)
	return
}

func editPoolProof(t *testing.T, proof, from, to string) string {
	t.Helper()
	edited := strings.Replace(proof, from, to, 1)
	if edited == proof {
		t.Fatal("missing certificate field", from)
	}
	return edited
}

func rejectPoolEdit(t *testing.T, proof, from, to string) {
	t.Helper()
	if _, err := verify.Check(t.Context(), editPoolProof(t, proof, from, to)); err == nil || !strings.Contains(err.Error(), "error") {
		t.Fatalf("Lean should reject %q: %v", to, err)
	}
}

// Compare the serialized instructions with the independently explored
// graph, including moves the policy will suppress. Every enabled edge
// changes exactly one depth, revealing the correct lane and direction.
func checkPoolPlan(t *testing.T, r link.PoolReport, proof string) {
	t.Helper()
	requireLinkLean(t)
	data, _, err := verify.RenderPoolPlan(t.Context(), proof)
	if err != nil {
		t.Fatal(err)
	}
	var plan struct {
		Slots, Threshold int
		Depth            []int
		Roles            []struct {
			Phase  int
			Paused bool
			Steps  []struct {
				Route    int
				Send     bool
				Withhold []int
			}
		}
	}
	if err := json.Unmarshal(data, &plan); err != nil {
		t.Fatal(err)
	}
	root := r.Cuts[0]
	if plan.Slots != r.Input.Slots || plan.Threshold != *r.Threshold ||
		len(plan.Roles) != len(r.Participants) || !slices.Equal(plan.Depth, root.Depth) {
		t.Fatalf("wrong installation: %s", data)
	}
	for i, role := range plan.Roles {
		if role.Phase != root.Phase[i] || role.Paused != slices.Contains(r.Input.Paused, r.Participants[i].Name) {
			t.Fatalf("wrong starting role %d: %+v", i, role)
		}
		for k, cut := range r.Cuts {
			j := cut.Phase[i]
			op := role.Steps[j]
			d := cut.Depth[op.Route]
			// Recompute the cost of the proposed send from scratch.
			fits := d > 0
			if op.Send {
				total := 0
				for lane, depth := range cut.Depth {
					if lane == op.Route {
						depth++
					}
					total += max(1, depth)
				}
				fits = total <= plan.Slots
			}
			m := cut.Moves[i]
			if (m != nil) != (!role.Paused && fits) {
				t.Fatalf("cut %d, actor %d: wrong availability at depths %v", k, i, cut.Depth)
			}
			if m == nil {
				continue
			}
			next := r.Cuts[m.Next]
			delta := -1
			if op.Send {
				delta = 1
			}
			if next.Depth[op.Route] != d+delta || next.Phase[i] != (j+1)%len(role.Steps) {
				t.Fatalf("cut %d, actor %d: wrong instruction %+v", k, i, op)
			}
			key := link.PoolKey{Actor: i, Phase: j, Depth: min(plan.Threshold, d)}
			if slices.Contains(op.Withhold, key.Depth) != slices.Contains(r.Withhold, key) {
				t.Fatalf("cut %d: wrong decision for %+v", k, key)
			}
		}
	}
}

func TestPoolObservation(t *testing.T) {
	dir := t.TempDir()
	for _, tc := range []struct{ slots, best, worst, threshold int }{
		{3, 4, 4, 0}, {4, 6, 5, 1}, {5, 8, 7, 2},
	} {
		t.Run(fmt.Sprint(tc.slots), func(t *testing.T) {
			input := savePoolFile(t, dir, "budget.json", fmt.Sprintf(`{"format":"koto/pool/1","slots":%d,"paused":["Cy"]}`, tc.slots))
			got, proof, err := link.PreparePool(t.Context(), gates, input)
			if err != nil {
				t.Fatal(err)
			}
			best, worst := countGates(tc.slots)
			if best != tc.best || worst != tc.worst || got.Cuts[0].Remaining == nil || *got.Cuts[0].Remaining != best ||
				got.Threshold == nil || *got.Threshold != tc.threshold || (got.Obstruction == nil) != (tc.threshold == 0) {
				t.Fatalf("exhaustive lengths %d..%d, report %+v", worst, best, got)
			}
			checkPoolPlan(t, got, proof)
			if tc.slots == 5 {
				// The 18 cuts split into two blocks. An incorrect offset
				// would identify the last cut on the left with the first on the right.
				rejectPoolEdit(t, proof, ".join 9 ", ".join 8 ")
			}
			if tc.slots != 4 {
				return
			}
			if !slices.Equal(got.Withhold, []link.PoolKey{{Actor: 1, Phase: 0, Depth: 1}}) {
				t.Fatal(got.Withhold)
			}
			for _, change := range [][2]string{
				{"def slots : Nat := 4", "def slots : Nat := 3"},
				{"some 6,[", "some 5,["},
				{"some (1,true)", "some (2,true)"},
				{"some (10,false)", "some (10,true)"},
				{"def threshold : Nat := 1", "def threshold : Nat := 2"},
				{"[(8,1,0,1)]", "[(8,1,0,0)]"},
				{"[(8,1,0,1)]", "[(9,1,0,1)]"},  // Bo is disabled at the same depth.
				{"[(8,1,0,1)]", "[(12,1,0,1)]"}, // No such cut.
				{"[(8,1,0,1)]", "[]"},
				{"[(0,0),(0,1),", "[(0,1),"},
				{"[(0,0),(0,1),", "[(0,1),(0,1),"},
			} {
				rejectPoolEdit(t, proof, change[0], change[1])
			}
		})
	}
}

func TestPoolHistory(t *testing.T) {
	dir := t.TempDir()
	input := func(data string) string {
		return savePoolFile(t, dir, "budget.json", `{"format":"koto/pool/1",`+data+"}")
	}
	for _, tc := range []struct{ data, want string }{
		{`"slots":2`, "one slot"},
		{`"slots":4,"history":["Cy"]`, "cannot commit"},
		{`"slots":3,"history":["Ada","Ada","Ada"]`, "history[2]"},
		{`"slots":4,"history":["Other"]`, "unknown"},
		{`"slots":4,"paused":["Ada","Ada"]`, "repeated"},
	} {
		if _, _, e := link.PreparePool(t.Context(), gates, input(tc.data)); e == nil || !strings.Contains(e.Error(), tc.want) {
			t.Errorf("%s: %v", tc.data, e)
		}
	}
	r, proof, err := link.PreparePool(t.Context(), gates, input(`"slots":4,"history":["Ada","Cy"],"paused":["Cy"]`))
	if err != nil {
		t.Fatal(err)
	}
	s := r.Cuts[0]
	if !slices.Equal(s.Phase, []int{1, 0, 1}) || !slices.Equal(s.Depth, []int{0, 0, 0}) || s.Moves[2] != nil {
		t.Fatal(s)
	}
	checkPoolPlan(t, r, proof)
	r, proof, err = link.PreparePool(t.Context(), gates, input(`"slots":4`))
	if err != nil {
		t.Fatal(err)
	}
	if r.Threshold == nil || *r.Threshold != 0 || len(r.Withhold) != 0 || r.Cuts[0].Remaining != nil {
		t.Fatal(r)
	}
	checkPoolPlan(t, r, proof)

	// Cy really can reach cut 1 from cut 22. But 22 was discovered
	// through 1, so using that edge as the parent would close a cycle.
	if m := r.Cuts[22].Moves[2]; m == nil || m.Next != 1 {
		t.Fatal("missing return edge")
	}
	rejectPoolEdit(t, proof, "[(0,0),(0,1),", "[(22,2),(0,1),")

	// With everyone paused the root itself is the entire tree.
	r, proof, err = link.PreparePool(t.Context(), gates, input(`"slots":4,"paused":["Ada","Bo","Cy"]`))
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Cuts) != 1 || r.Cuts[0].Remaining == nil || *r.Cuts[0].Remaining != 0 {
		t.Fatal(r)
	}
	checkPoolPlan(t, r, proof)
}

const detour = "../../examples/relay/detour"

// Ada's next bit goes to Cy. At phase zero with one bit already on
// that lane, only the empty queue to Bo makes this exception safe.
func TestPoolNeedsMoreThanOneQueue(t *testing.T) {
	r, proof, err := link.PreparePool(t.Context(), detour+"/link.json", detour+"/pause.json")
	if err != nil {
		t.Fatal(err)
	}
	if r.Threshold != nil || r.Obstruction == nil || *r.Obstruction != 17 ||
		r.Cuts[0].Remaining == nil || *r.Cuts[0].Remaining != 9 {
		t.Fatal(r)
	}
	if !strings.Contains(r.LocalHint(), `allow "Ada" at phase 0 and next depth 1 when the queue from "Ada" to "Bo" is empty`) {
		t.Fatal(r.LocalHint())
	}
	if !slices.Equal(r.Withhold, []link.PoolKey{{Actor: 0, Phase: 0, Depth: 1}, {Actor: 1, Phase: 0, Depth: 2}}) {
		t.Fatal(r.Withhold)
	}
	for _, i := range []int{6, 17} {
		c := r.Cuts[i]
		if c.Phase[0] != 0 || c.Depth[0] != 1 || c.Moves[0] == nil || c.Moves[0].Optimal != (i == 17) {
			t.Fatal(i, c)
		}
	}

	// Check the rule on all cuts, including those reached by suboptimal
	// moves before installation. Both thresholds 1 and 2 must work.
	for threshold := 0; threshold <= r.Input.Slots+1; threshold++ {
		works := true
		for _, s := range r.Cuts {
			live, covered := false, false
			for i, m := range s.Moves {
				if m == nil {
					continue
				}
				live = true
				phase := s.Phase[i]
				if phase == 0 && (i == 0 && s.Depth[0] == 1 && s.Depth[1] >= threshold ||
					i == 1 && s.Depth[2] == 2) {
					continue
				}
				works = works && m.Optimal
				covered = true
			}
			works = works && live == covered
		}
		if works != (threshold == 1 || threshold == 2) {
			t.Fatalf("threshold %d works=%v", threshold, works)
		}
	}
	replayFIFO(t, proof)
	rejectPoolEdit(t, proof, "(6,0,0,1)", "(17,0,0,1)")
	rejectPoolEdit(t, proof, "otherRoute : Route := (0,1)", "otherRoute : Route := (0,2)")
	rejectPoolEdit(t, proof, "reading true 0 2", "reading true 0 3")
}

// At five slots a losing occurrence matches both adjacent depths at
// the obstruction. A can use the worker's spare count instead. With
// six slots a comparison on the incoming queue suffices.
func TestPoolProbeInRing(t *testing.T) {
	dir := t.TempDir()
	savePoolFile(t, dir, "batch.koto", `role Batch {
  session !Bool.!Bool.!Bool.?Bool.?Bool.?Bool.repeat;
  start Pass();
  state Pass() {
    send true; send true; send true;
    recv Bool as x; recv Bool as y; recv Bool as z;
    become Pass();
  }
}`)
	path := savePoolFile(t, dir, "link.json", `{"format":"koto/link/1","roles":[
  {"name":"A","source":"batch.koto","peers":["B","B","B","C","C","C"]},
  {"name":"B","source":"batch.koto","peers":["C","C","C","A","A","A"]},
  {"name":"C","source":"batch.koto","peers":["A","A","A","B","B","B"]}]}`)
	for _, slots := range []int{5, 6} {
		input := savePoolFile(t, dir, "budget.json", fmt.Sprintf(`{"format":"koto/pool/1","slots":%d}`, slots))
		r, proof, err := link.PreparePool(t.Context(), path, input)
		if err != nil {
			t.Fatal(err)
		}
		if r.Threshold != nil || r.Obstruction == nil {
			t.Fatalf("expected an obstruction with %d slots", slots)
		}
		if slots == 5 && !strings.Contains(r.LocalHint(), "the worker has at least 2 spare slots") ||
			slots == 6 && !strings.Contains(r.LocalHint(), `from "C" to "A" holds fewer than 2 bits`) {
			t.Fatalf("slots=%d hint=%q", slots, r.LocalHint())
		}
		replayFIFO(t, proof)
	}
}

func TestPoolClipsLosingDepths(t *testing.T) {
	// Move Ada's direct send to the end of the round.
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS(detour)); err != nil {
		t.Fatal(err)
	}
	path := savePoolFile(t, dir, "link.json", `{"format":"koto/link/1","roles":[
  {"name":"Ada","source":"lead.koto","peers":["Bo","Bo","Cy"]},
  {"name":"Bo","source":"partner.koto","peers":["Cy","Cy","Ada","Ada"]},
  {"name":"Cy","source":"finish.koto","peers":["Bo","Bo","Ada"]}]}`)
	input := savePoolFile(t, dir, "budget.json", `{"format":"koto/pool/1","slots":6,"paused":["Cy"]}`)
	r, proof, err := link.PreparePool(t.Context(), path, input)
	if err != nil {
		t.Fatal(err)
	}

	// The second send to B loses progress at three different depths.
	// A single emptiness test covers all three. A losing cut at depth
	// three or at depth one can justify the same withheld key.
	var depths []int
	for _, s := range r.Cuts {
		if m := s.Moves[0]; s.Phase[0] == 1 && m != nil && !m.Optimal {
			depths = append(depths, s.Depth[0])
		}
	}
	slices.Sort(depths)
	depths = slices.Compact(depths)
	if !slices.Equal(depths, []int{1, 2, 3}) ||
		r.Threshold == nil || *r.Threshold != 1 ||
		!slices.Equal(r.Withhold, []link.PoolKey{{Actor: 0, Phase: 1, Depth: 1}}) {
		t.Fatal(depths, r.Threshold, r.Withhold)
	}
	checkPoolPlan(t, r, proof)
	replayFIFO(t, editPoolProof(t, proof, "[(9,0,1,1)]", "[(25,0,1,1)]"))
}
