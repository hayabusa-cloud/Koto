// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func writePlan(b *strings.Builder, name string, needs []slotDemand) {
	items := make([]string, 0, len(needs))
	for _, d := range needs {
		items = append(items, fmt.Sprintf("⟨(%d,%d),%d⟩", d.edge[0], d.edge[1], d.slots))
	}
	fmt.Fprintf(b, "def %s : Plan := [%s]\n", name, strings.Join(items, ", "))
}

func writeAllocation(b *strings.Builder, name string, edges []route, slots []int) {
	var needs []slotDemand
	for i, width := range slots {
		if width != 0 {
			needs = append(needs, slotDemand{edges[i], width})
		}
	}
	writePlan(b, name, needs)
}

func numberedList(b *strings.Builder, name, prefix string, count int) {
	names := make([]string, count)
	for i := range names {
		names[i] = fmt.Sprintf("%s%d", prefix, i)
	}
	fmt.Fprintf(b, "def %s : List Plan := [%s]\n", name, strings.Join(names, ", "))
}

// Each theorem discharges the current head of the concrete list.
func membershipProof(b *strings.Builder, count int, claim func(int) string) {
	for i := range count {
		fmt.Fprintf(b, "List.forall_mem_cons.mpr ⟨%s, ", claim(i))
	}
	b.WriteString("(fun _ mem => nomatch mem)" + strings.Repeat("⟩", count) + "\n")
}

func placementCertificate(net network, layout queueLayout, report PlacementReport, successes []fifoRun, failures []failedPlacement, recurring []*lang.Role) string {
	var b strings.Builder
	b.WriteString("import Proof\nopen Koto Koto.Link Koto.Link.Buffered Koto.Link.Buffered.Placement\nnamespace Koto.PlacementCertificate\nset_option maxRecDepth 32768\nset_option maxHeartbeats 12000000\n")
	if recurring != nil {
		writeRecurringNetwork(&b, net, recurring)
	} else {
		for i, ep := range net.endpoints {
			var value *lang.Value
			if len(successes) != 0 {
				value = &successes[0].returns[i]
			}
			writeRole(&b, i, ep, value)
			if ep.Image != nil {
				fmt.Fprintf(&b, "def image%d : Branch.Code := %s\n", i, ep.Program.LeanCode(ep.Image))
				fmt.Fprintf(&b, "theorem installed%[1]d : Branch.Represents image%[1]d 0 start%[1]d.program := Branch.matchCode_sound (by decide)\n#print axioms installed%[1]d\n", i)
			}
		}
		if net.wiring != nil {
			writeWiringProof(&b, net.roles, *net.wiring)
		}
		writeNetworks(&b, len(net.roles), len(successes) > 0)
	}
	b.WriteString("def start : Room initial.size := ⟨startNetwork, empty⟩\n")
	if len(successes) > 0 {
		b.WriteString("def finish : Room initial.size := ⟨endNetwork, empty⟩\ntheorem returned : ∀ i, (finish.roles i).returned = true := by decide\n")
	}
	for i, run := range successes {
		writeAllocation(&b, fmt.Sprintf("allocation%d", i), layout.edges, report.Allocations[i])
		writeTurns(&b, fmt.Sprintf("history%d", i), run.turns)
		fmt.Fprintf(&b, "theorem composed%[1]d : Buffered.Run (assigned allocation%[1]d) start history%[1]d finish := checked_complete (by decide) (by decide) (by decide)\n", i)
		fmt.Fprintf(&b, "theorem works%[1]d : CanReturn (assigned allocation%[1]d) start := ⟨_, _, composed%[1]d, returned, rfl⟩\n", i)
	}
	numberedList(&b, "allocations", "allocation", len(successes))
	for i, bad := range failures {
		writeAllocation(&b, fmt.Sprintf("old%d", i), layout.edges, bad.slots)
		writeTurns(&b, fmt.Sprintf("blocked%d", i), bad.run.turns)
		writePlan(&b, fmt.Sprintf("clause%d", i), bad.run.demands)
		fmt.Fprintf(&b, "def cut%[1]d := after (assigned old%[1]d) start blocked%[1]d\ntheorem reached%[1]d : Buffered.Run (assigned old%[1]d) start blocked%[1]d cut%[1]d := checked_run (by decide)\n", i)
		fmt.Fprintf(&b, "theorem demand%[1]d (b : Capacity) (success : CanReturn b start) : Hits b clause%[1]d := by\n  have cutNames : demandsAt (assigned old%[1]d) cut%[1]d = clause%[1]d := by decide\n  rw [← cutNames]\n  apply stall_requires reached%[1]d (stopped_of_no_turn (by decide)) _ success\n  intro final\n", i)
		if bad.run.pending >= 0 {
			fmt.Fprintf(&b, "  have pending : (cut%d.roles %d).returned = false := by decide\n  simp [final.1 %d] at pending\n", i, bad.run.pending, bad.run.pending)
		} else {
			fmt.Fprintf(&b, "  have unread : (cut%d.queues (%d,%d)).isEmpty = false := by decide\n  simp [final.2, empty] at unread\n", i, bad.run.unread[0], bad.run.unread[1])
		}
	}
	numberedList(&b, "requirements", "clause", len(failures))
	b.WriteString("theorem working : ∀ p ∈ allocations, CanReturn (assigned p) start :=\n  ")
	membershipProof(&b, len(successes), func(i int) string { return fmt.Sprintf("works%d", i) })
	b.WriteString("theorem necessary (b : Capacity) (_run : CanReturn b start) : Satisfies b requirements :=\n  ")
	membershipProof(&b, len(failures), func(i int) string { return fmt.Sprintf("demand%d b _run", i) })
	b.WriteString(`theorem everyAllocation (b : Capacity) : CanReturn b start ↔ ∃ p ∈ allocations, Meets b p :=
  placements_iff working necessary (by decide) b
theorem byRequirements (b : Capacity) : CanReturn b start ↔ Satisfies b requirements :=
  ⟨necessary b, fun sat => (everyAllocation b).mpr
    ((covered_iff allocations [] requirements).mp (by decide) b (by simp [Meets]) sat)⟩
theorem minimalAllocations (b : Capacity) : Minimal start b ↔ ∃ p ∈ allocations, b = assigned p :=
  minimal_iff everyAllocation (by decide) b
theorem affordable (price : Capacity → Nat) (mono : ∀ a b, Below a b → price a ≤ price b) (limit : Nat) :
    (∃ b, CanReturn b start ∧ price b ≤ limit) ↔ ∃ p ∈ allocations, price (assigned p) ≤ limit :=
  budget_iff everyAllocation price mono limit
#print axioms everyAllocation
#print axioms byRequirements
#print axioms minimalAllocations
#print axioms affordable
`)
	if len(successes) > 0 {
		b.WriteString(`theorem maximal {b w u} (choice : ∃ p ∈ allocations, Meets b p)
    (r : Buffered.Run b start w u) (stop : Buffered.Stopped b u) :
    u = finish ∧ ∀ i : Fin initial.size, localWord i w = localWord i history0 :=
  same_result composed0 returned ((everyAllocation b).mpr choice) r stop
#print axioms maximal
`)
	}
	if recurring != nil {
		b.WriteString(`theorem rounds (b : Capacity) (k : Nat) :
    (∃ h, Role.FIFO.Executes b team (k+1) h) ↔ ∃ p ∈ allocations, Meets b p :=
  (Role.FIFO.horizon_iff checkedTeam k).trans (everyAllocation b)
theorem resize {old next : Capacity} {w : List Turn} {q : Queues}
    (approved : Satisfies next requirements) (k : Nat)
    (past : Role.FIFO.Trace old team empty (fun _ => 0) w)
    (wire : drain old empty w = some q) (fit : Fits next q)
    (order : ∀ i : Fin initial.size, (localWord i (w.map Role.FIFO.erase)).IsPrefix
      ((Role.FIFO.copies (team i).slots k).map Role.FIFO.marker)) :
    ∃ tail, drain next q tail = some empty ∧
      Role.FIFO.Executes (fun r => max (old r) (next r)) team k (w ++ tail) :=
  Role.FIFO.resize checkedTeam ((byRequirements next).mpr approved) k past wire fit order
theorem lasting {old next : Capacity} {w : List Turn} {q : Queues} {k : Nat}
    (past : Role.FIFO.Trace old team empty (fun _ => 0) w)
    (wire : drain old empty w = some q) (fit : Fits next q)
    (early : ∀ i : Fin initial.size, (localWord i (w.map Role.FIFO.erase)).IsPrefix
      ((Role.FIFO.copies (team i).slots k).map Role.FIFO.marker)) :
    (∃ tail, drain next q tail = some empty ∧
      Role.FIFO.Executes (fun r => max (old r) (next r)) team (k+1) (w ++ tail)) ↔
    Satisfies next requirements :=
  (Role.FIFO.resize_iff checkedTeam past wire fit early).trans (byRequirements next)
#print axioms lasting
#print axioms resize
#print axioms rounds
`)
		for i := range successes {
			writeRepeatedPlan(&b, fmt.Sprintf("(assigned allocation%d)", i), fmt.Sprint(i))
		}
	} else if len(successes) > 0 {
		for i, ep := range net.endpoints {
			fmt.Fprintf(&b, "theorem role%[1]d : replayPorts start%[1]d (localWord %[1]d history0) = some end%[1]d := by decide\n", i)
			fmt.Fprintf(&b, "theorem source%[1]d : ∃ p env, Surface.Run ⟨src%[1]d, [], start%[1]d.state⟩ ((localWord %[1]d history0).map Port.reply) ⟨p, env, ⟨[], none⟩⟩ ∧ Surface.Returns p env %[2]s := Buffered.source_return specialized%[1]d role%[1]d\n", i, lang.LeanValue(successes[0].returns[i]))
			if ep.Image != nil {
				fmt.Fprintf(&b, "theorem imageRun%[1]d : ∃ pc, Branch.MachineRun image%[1]d ⟨0, start%[1]d.state⟩ ((localWord %[1]d history0).map Port.reply) ⟨pc, end%[1]d.state⟩ ∧ Branch.Represents image%[1]d pc end%[1]d.program := (Buffered.source_run role%[1]d).machine_run installed%[1]d\n#print axioms imageRun%[1]d\n", i)
			}
		}
	}
	b.WriteString("end Koto.PlacementCertificate\n")
	return b.String()
}
