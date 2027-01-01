// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// Each split carries a proof that its offset is the left table's length.
func writePoolIndex(b *strings.Builder, rows []string) {
	if len(rows) <= 16 {
		fmt.Fprintf(b, "(.leaf [%s])", strings.Join(rows, ", "))
		return
	}
	mid := len(rows) / 2
	fmt.Fprintf(b, "(.join %d ", mid)
	writePoolIndex(b, rows[:mid])
	b.WriteByte(' ')
	writePoolIndex(b, rows[mid:])
	b.WriteString(" rfl)")
}

func (p pool) certificate(roles []*lang.Role, report PoolReport, tree []discovery, witnesses map[PoolKey]int) string {
	var b strings.Builder
	b.WriteString(`import Proof
open Koto Koto.Link Koto.Link.Buffered
namespace Koto.PoolCertificate
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
`)
	writeRecurringNetwork(&b, p.net, roles)
	lanes := make([]string, len(p.layout.edges))
	for i, edge := range p.layout.edges {
		lanes[i] = fmt.Sprintf("(%d,%d)", edge[0], edge[1])
	}
	fmt.Fprintf(&b, `open Role.Pool
abbrev Actor := Fin initial.size
def routes : List Route := [%s]
def slots : Nat := %d
def history : List Actor := %s
def paused : List Actor := %s
def system := step team slots paused
def origin := start initial.size routes
theorem layout : Layout team routes := by decide +kernel
theorem fits : charge origin.depth ≤ slots := by decide +kernel
`, strings.Join(lanes, ", "), p.slots, natList(p.history), natList(p.paused))

	rows := make([]string, len(report.Cuts))
	for i, r := range report.Cuts {
		rows[i] = fmt.Sprintf("row%d", i)
		left := "none"
		if r.Remaining != nil {
			left = fmt.Sprintf("some %d", *r.Remaining)
		}
		moves := make([]string, len(r.Moves))
		for j, m := range r.Moves {
			moves[j] = "none"
			if m != nil {
				moves[j] = fmt.Sprintf("some (%d,%t)", m.Next, m.Optimal)
			}
		}
		fmt.Fprintf(&b, "def %s : Role.Pool.Row initial.size := ⟨⟨%s,routes.zip %s⟩,%s,[%s]⟩\n",
			rows[i], natList(r.Phase), natList(r.Depth), left, strings.Join(moves, ","))
	}
	b.WriteString("def tree : List (Nat × Actor) := [")
	for k, d := range tree {
		if k != 0 {
			b.WriteByte(',')
		}
		fmt.Fprintf(&b, "(%d,%d)", d.parent, d.actor)
	}
	b.WriteString("]\n")
	reasons := make([]string, len(report.Withhold))
	for i, k := range report.Withhold {
		reasons[i] = fmt.Sprintf("(%d,%d,%d,%d)", witnesses[k], k.Actor, k.Phase, k.Depth)
	}
	if report.Threshold != nil {
		fmt.Fprintf(&b, "def threshold : Nat := %d\n", *report.Threshold)
	}
	b.WriteString("def directory : Role.Pool.Index initial.size := ")
	writePoolIndex(&b, rows)
	fmt.Fprintf(&b, `
abbrev rows := directory.rows
def reasons : List (Nat × Key initial.size) := [%s]
def withheld := reasons.map Prod.snd
abbrev root := row0.cut
theorem reached : walk (step team slots []) origin history = some root := by decide +kernel
theorem checked : Valid system root rows :=
  certify directory (parents := tree) rfl (by decide +kernel) (by decide +kernel)
theorem progress {r} (m : r ∈ rows) (k : Nat) :
    Can system r.cut k ↔ admits r.remaining k := horizon_iff checked m k
theorem optimal {r} (m : r ∈ rows) {i u} (e : system r.cut i = some u) :
    grant r i = true ↔ ∀ k, Can system r.cut (k+1) → Can system u k :=
  grant_iff checked m e
abbrev observed := queued team
theorem sourcePlay : Continues team slots history root :=
  Role.Pool.live checkedTeam fits reached
#print axioms sourcePlay
theorem continue_play :
    ∃ pc q, ∀ xs v, walk system root xs = some v → Executes team slots root v pc q xs := by
  obtain ⟨_,pc,q,_,_,_,resume⟩ := handoff checkedTeam (begin_run checkedTeam routes) fits reached
  exact ⟨pc,q,resume paused⟩
#print axioms layout
#print axioms progress
#print axioms optimal
#print axioms continue_play
`, strings.Join(reasons, ", "))
	if report.Threshold == nil {
		b.WriteString("abbrev visible := observed\n")
	} else {
		b.WriteString("abbrev visible := limit observed threshold\n")
	}
	b.WriteString(`theorem justified : Justified rows visible withheld :=
  directory.justified reasons (by decide +kernel)
`)
	if report.Obstruction != nil {
		if report.Threshold == nil {
			b.WriteString(`abbrev weaker := observed
abbrev blocked := withheld
theorem denied : Justified rows weaker blocked := justified
theorem safe : Safe rows observed (permit withheld) := by decide +kernel
#print axioms safe
`)
		} else {
			b.WriteString(`abbrev weaker := limit observed (threshold-1)
def blocked : List (Key initial.size) :=
  withheld.map fun k => (k.1,k.2.1,min (threshold-1) k.2.2)
theorem denied : Justified rows weaker blocked :=
  justified.clip (Nat.sub_le threshold 1)
`)
		}
		fmt.Fprintf(&b, `theorem excluded : ¬ Possible system root weaker :=
  obstruction (r := row%[1]d) (bad := blocked) checked denied
    (List.mem_of_getElem? (show rows[%[1]d]? = some row%[1]d from rfl)) (by decide) (by decide)
#print axioms excluded
`, *report.Obstruction)
	}
	if report.Threshold == nil {
		b.WriteString(`theorem localPolicy (k : Nat) : ¬ Possible system root (limit observed k) :=
  insufficient excluded k
`)
		if q := report.probe; q != nil {
			fmt.Fprintf(&b, "def probeKey : Key initial.size := (%d,%d,%d)\n", q.key.Actor, q.key.Phase, q.key.Depth)
			if q.route != nil {
				r := p.layout.edges[*q.route]
				fmt.Fprintf(&b, `def otherRoute : Route := (%d,%d)
theorem incident : otherRoute ∈ routes ∧ (otherRoute.1 = probeKey.1.val ∨
    otherRoute.2 = probeKey.1.val) := by decide +kernel
def reading (s : Cut) := load s.depth otherRoute
#print axioms incident
`, r[0], r[1])
			} else {
				writeWorkerReading(&b)
			}
			fmt.Fprintf(&b, `theorem bounds : Probe.Bounds rows observed withheld probeKey reading %[1]t %[2]d %[3]d := by
  decide +kernel
def refined (t : Nat) := Probe.refineAt observed probeKey (Probe.compareDepth reading %[1]t t)
theorem thresholds (t : Nat) : Possible system root (refined t) ↔ %[2]d < t ∧ t ≤ %[3]d :=
  Probe.interval checked justified safe bounds t
theorem assisted : Preserves system root (refined %[4]d) (Probe.allow withheld) :=
  Probe.controller checked safe bounds (by decide)
#print axioms thresholds
#print axioms assisted
`, q.below, q.lo, q.hi, q.lo+1)
		} else if report.shared != nil {
			p.writeShared(&b, report.shared)
		}
	} else {
		b.WriteString(`theorem controller : Preserves system root visible (permit withheld) :=
  (preserves_iff checked _).mpr (checkPolicy_iff.mp (by decide +kernel))
theorem safe : Safe rows visible (permit withheld) :=
  ((preserves_iff checked _).mp controller).1
theorem leastRestriction {p} (h : Preserves system root visible p) (i : Actor) (j d : Nat) :
    p i j d = true → permit withheld i j d = true :=
  greatest justified ((preserves_iff checked _).mp h).1 i j d
theorem localPolicy (k : Nat) : Possible system root (limit observed k) ↔ threshold ≤ k :=
  Role.Pool.minimum ⟨_,controller⟩ `)
		if *report.Threshold == 0 {
			b.WriteString("(fun h => (h rfl).elim)")
		} else {
			b.WriteString("(fun _ => excluded)")
		}
		b.WriteString(` k
def plan := Local.compile team routes slots paused row0 threshold withheld
theorem installed : plan.initial routes = root := by decide +kernel
theorem localSteps : plan.run routes = restrict system visible (permit withheld) :=
  Local.run_eq layout slots paused row0 threshold withheld
theorem initialCapacity : Local.Balanced routes slots root (root,plan.free) := by
  unfold Local.Balanced
  decide +kernel
theorem capacity (xs : List Actor) :
    Option.Rel (Local.Balanced routes slots)
      (walk (restrict system visible (permit withheld)) root xs)
      (plan.play routes (root,plan.free) xs) :=
  Local.play_exact layout slots paused row0 threshold withheld initialCapacity xs
theorem fullLength {a b : Cut} (reach : ∃ xs, walk system root xs = some a)
    {xs : List Actor} (path : walk (plan.run routes) a xs = some b)
    (stop : ∀ i : Actor, plan.run routes b i = none) :
    ¬ Can system a (xs.length + 1) := by
  rw [localSteps] at path stop
  exact maximal controller reach path stop
#print axioms leastRestriction
#print axioms installed
#print axioms localSteps
#print axioms initialCapacity
#print axioms capacity
#print axioms fullLength
`)
	}
	b.WriteString("#print axioms localPolicy\nend Koto.PoolCertificate\n")
	if report.Threshold != nil {
		b.WriteString(`
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one plan output path")
  Koto.Artifact.writeText path (Lean.toJson Koto.PoolCertificate.plan).compress
`)
	}
	return b.String()
}

func writeWorkerReading(b *strings.Builder) {
	b.WriteString(`def reading (s : Cut) := slots - charge s.depth
theorem workerReading {s x} (h : Local.Balanced routes slots s x) : reading s = x.2 := by
  unfold reading
  rw [← h.2.2, Nat.add_sub_cancel_left]
#print axioms workerReading
`)
}

// Report a lower bound only with an independently checked conflict
// for each named queue and the worker's spare count, in that order.
func (p pool) writeConflicts(b *strings.Builder, conflicts []inputConflict) {
	var refs []string
	for i, c := range conflicts {
		sample := "none"
		if i < len(p.layout.edges) {
			r := p.layout.edges[i]
			sample = fmt.Sprintf("some (%d,%d)", r[0], r[1])
		}
		refs = append(refs, fmt.Sprintf("(%s,%d,%s)", sample, c.at, natList(c.losses)))
	}
	fmt.Fprintf(b, `def sample : Option Route → Cut → Nat
  | none, s => slots - charge s.depth
  | some r, s => load s.depth r
def conflicts : List (Option Route × Nat × List Nat) := [%s]
theorem requiresTwo {v : View initial.size} (ok : Possible system root v) :
    ∀ r ∈ routes.map some ++ [none], ¬ Shared.Uses observed (sample r) v := by
  have checkedInputs : ∀ e ∈ conflicts,
      Shared.conflict directory observed (sample e.1) e.2 = true := by decide +kernel
  intro r mem
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp (show r ∈ conflicts.map Prod.fst from mem)
  exact Shared.excludes checked ok (checkedInputs e m)
#print axioms requiresTwo
`, strings.Join(refs, ", "))
}

// The same policy must work at both ends. At each neighboring
// threshold one reachable row rules out every policy on that view.
func (p pool) writeShared(b *strings.Builder, q *sharedProbe) {
	switch len(q.routes) {
	case 0:
		writeWorkerReading(b)
	case 1:
		lane := p.layout.edges[q.routes[0]]
		fmt.Fprintf(b, `def sharedRoute : Route := (%d,%d)
theorem listed : sharedRoute ∈ routes := by decide +kernel
def reading (s : Cut) := load s.depth sharedRoute
#print axioms listed
`, lane[0], lane[1])
	case 2:
		first, second := p.layout.edges[q.routes[0]], p.layout.edges[q.routes[1]]
		fmt.Fprintf(b, `def sharedRoute : Route := (%d,%d)
def secondRoute : Route := (%d,%d)
theorem listed : sharedRoute ∈ routes ∧ secondRoute ∈ routes ∧
    sharedRoute ≠ secondRoute := by decide +kernel
def reading (s : Cut) := load s.depth sharedRoute + load s.depth secondRoute
#print axioms listed
`, first[0], first[1], second[0], second[1])
		if len(q.conflicts) != 0 {
			p.writeConflicts(b, q.conflicts)
		}
	}
	keys := func(list []PoolKey) string {
		var items []string
		for _, k := range list {
			items = append(items, fmt.Sprintf("(%d,%d,%d)", k.Actor, k.Phase, k.Depth))
		}
		return "[" + strings.Join(items, ", ") + "]"
	}
	fmt.Fprintf(b, `def refined := Shared.observe observed reading
def assistedPolicy := Shared.allow withheld %s %s
`, keys(q.below), keys(q.atLeast))
	exclude := func(name string, t, row int) {
		fmt.Fprintf(b, `theorem %[1]s : ¬ Possible system root (refined %[2]d) :=
  Shared.blocked (a := row%[3]d) checked
    (List.mem_of_getElem? (show rows[%[3]d]? = some row%[3]d from rfl)) (by decide) (by decide +kernel)
`, name, t, row)
	}
	exclude("tooLow", q.lo, q.left)
	exclude("tooHigh", q.hi+1, q.right)
	fmt.Fprintf(b, `theorem assisted : Preserves system root (refined %d) assistedPolicy :=
  (preserves_iff checked _).mpr (checkPolicy_iff.mp (by decide +kernel))
`, q.lo+1)
	last := "assisted"
	if q.lo+1 != q.hi {
		last = "lastPolicy"
		fmt.Fprintf(b, `theorem lastPolicy : Preserves system root (refined %d) assistedPolicy :=
  (preserves_iff checked _).mpr (checkPolicy_iff.mp (by decide +kernel))
`, q.hi)
	}
	fmt.Fprintf(b, `theorem thresholds (t : Nat) : Possible system root (refined t) ↔ %[1]d < t ∧ t ≤ %[2]d :=
  Shared.interval tooLow assisted %[3]s tooHigh t
theorem throughout (t : Nat) (l : %[1]d < t) (h : t ≤ %[2]d) :
    Preserves system root (refined t) assistedPolicy :=
  Shared.controller assisted %[3]s l h
#print axioms thresholds
#print axioms assisted
#print axioms throughout
`, q.lo, q.hi, last)
}
