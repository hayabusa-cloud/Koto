// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func resizeCertificate(net network, c cutSpec, edges []route, report ResizeReport, ref []fifoTurn, histories [][]fifoTurn) string {
	var b strings.Builder
	b.WriteString("import Proof\nopen Koto Koto.Link Koto.Link.Buffered Koto.Link.Buffered.Resize\nnamespace Koto.ResizeCertificate\nset_option maxRecDepth 32768\nset_option maxHeartbeats 12000000\n")
	for i, ep := range net.endpoints {
		// Bind each formal role number to its external name and input bytes
		// in the certificate digest. Hex preserves arbitrary UTF-8 names.
		fmt.Fprintf(&b, "-- role %d, name (UTF-8 hex) %x, source SHA-256 %s\n", i, net.roles[i].Name, ep.hash)
		writeRole(&b, i, ep, nil)
	}
	if net.wiring != nil {
		writeWiringProof(&b, net.roles, *net.wiring)
	}
	writeNetworks(&b, len(net.roles), false)
	writeCapacity(&b, "old", len(net.roles), c.capacities)
	writeTurns(&b, "reference", ref)
	var positions, runs []string
	for i, role := range net.roles {
		positions = append(positions, strconv.Itoa(report.Positions[role.Name]))
		name := fmt.Sprintf("schedule%d", i)
		writeTurns(&b, name, histories[i])
		runs = append(runs, name)
	}
	fmt.Fprintf(&b, "def requested : List Nat := [%s]\n", strings.Join(positions, ","))
	fmt.Fprintf(&b, "def schedules : Vector (List Turn) %d := #v[%s]\n", len(runs), strings.Join(runs, ","))
	b.WriteString(`def position (i : Nat) : Nat := (requested[i]?).getD 0
def history (i : Fin initial.size) := schedules[i]
def start : Room initial.size := ⟨startNetwork,empty⟩
def committed := slice position reference
def cut := after old start committed
theorem oldRun : Buffered.Run old start reference (after old start reference) := checked_run (by decide)
theorem oldStop : Buffered.Stopped old (after old start reference) := stopped_of_no_turn (by decide)
theorem reached : Buffered.Run old start committed cut := checked_run (by decide)
theorem positions : ∀ i : Fin initial.size, (localWord i committed).length = position i := by decide
theorem localRun (i : Fin initial.size) : Branch.Run (start.roles i).config
    ((localWord i committed).map Port.reply) (cut.roles i).config :=
  Buffered.source_run (((run_iff ..).mp reached).2.2 i)
`)
	for i, ep := range net.endpoints {
		fmt.Fprintf(&b, "theorem source%[1]d : ∃ p env, Surface.Run ⟨src%[1]d, [], start%[1]d.state⟩ ((localWord %[1]d committed).map Port.reply) ⟨p,env,(cut.roles %[1]d).state⟩ ∧ Surface.Specializes p env (cut.roles %[1]d).program := Surface.Specializes.source_run (localRun %[1]d) (Surface.specialize_sound specialized%[1]d)\n", i)
		if ep.Image != nil {
			fmt.Fprintf(&b, "def image%d : Branch.Code := %s\n", i, ep.Program.LeanCode(ep.Image))
			fmt.Fprintf(&b, "theorem installed%[1]d : Branch.Represents image%[1]d 0 start%[1]d.program := Branch.matchCode_sound (by decide)\n", i)
			fmt.Fprintf(&b, "theorem imageRun%[1]d : ∃ pc, Branch.MachineRun image%[1]d ⟨0,start%[1]d.state⟩ ((localWord %[1]d committed).map Port.reply) ⟨pc,(cut.roles %[1]d).state⟩ ∧ Branch.Represents image%[1]d pc (cut.roles %[1]d).program := (localRun %[1]d).machine_run installed%[1]d\n#print axioms imageRun%[1]d\n", i)
		}
	}
	b.WriteString("def reported : Route → Nat × Bound\n")
	for i, edge := range edges {
		row := report.Routes[i]
		fmt.Fprintf(&b, "  | (%d,%d) => (%d, ⟨%d,%t⟩)\n", edge[0], edge[1], row.Old, row.Minimum, row.Fixed)
	}
	b.WriteString("  | r => (old r, ⟨0,false⟩)\ndef pending : Route → List Sequence.Value\n")
	for i, edge := range edges {
		var values []string
		for _, value := range report.Routes[i].Queued {
			values = append(values, lang.LeanValue(value))
		}
		if len(values) != 0 {
			fmt.Fprintf(&b, "  | (%d,%d) => [%s]\n", edge[0], edge[1], strings.Join(values, ","))
		}
	}
	b.WriteString(`  | _ => []
theorem payloads : ∀ a b : Fin initial.size, cut.queues (a,b) = pending (a,b) := by decide
theorem widths : ∀ a b : Fin initial.size, (reported (a,b)).1 = old (a,b) := by decide
theorem replay : ∀ i : Fin initial.size, checks old i cut (history i) = true := by decide
theorem bounds : ∀ a b : Fin initial.size, a ≠ b →
    limits old a b (visits old cut (history b)) = (reported (a,b)).2 := by decide
theorem everyResize (next : Capacity) : Fits next cut.queues ∧ Buffered.SameBehavior old next cut cut ↔
    ∀ a b : Fin initial.size, a ≠ b → (reported (a,b)).2.allows (reported (a,b)).1 (next (a,b)) := by
  simpa only [widths] using all_resizes reached history replay (fun r => (reported r).2) bounds next
#print axioms positions
#print axioms payloads
#print axioms everyResize
`)
	if report.Authorization != nil {
		writeCapacity(&b, "proposed", len(net.roles), *c.proposed)
		writeProgressGuard(&b, edges, report.Authorization)
	}
	if report.Monitor != nil {
		writeMonitor(&b, edges, report.Monitor, report.Authorization != nil)
	}
	b.WriteString("end Koto.ResizeCertificate\n")
	return b.String()
}

func writeCapacity(b *strings.Builder, name string, roles int, c capacities) {
	fmt.Fprintf(b, "def %s : Capacity\n", name)
	for a := range roles {
		for recipient := range roles {
			if width, ok := c.overrides[route{a, recipient}]; ok {
				fmt.Fprintf(b, "  | (%d,%d) => %d\n", a, recipient, width)
			}
		}
	}
	fmt.Fprintf(b, "  | _ => %d\n", c.uniform)
}

func leanClause(clause []ProgressThreshold) string {
	var terms []string
	for _, t := range clause {
		terms = append(terms, fmt.Sprintf("(%d,%d)", t.Role, t.Position))
	}
	return "[" + strings.Join(terms, ",") + "]"
}

func writeCeiling(b *strings.Builder, maximum []int) {
	var counts []string
	for _, count := range maximum {
		counts = append(counts, strconv.Itoa(count))
	}
	fmt.Fprintf(b, "def ceiling : Vector Nat initial.size := #v[%s]\n", strings.Join(counts, ","))
}

const reportBase = "def base (i : Fin initial.size) := position i\n"
const ceilingProof = `theorem maximumChecked : ∀ i : Fin initial.size, Reports.positions base (history i) i = ceiling[i] := by decide
theorem boundedReports {w u} (run : Buffered.Run old cut w u) :
    Lifetime.Causal.Below (Reports.positions base w) (fun i => ceiling[i]) :=
  fun i => Nat.le_trans (Reports.position_bound run base history replay i) (Nat.le_of_eq (maximumChecked i))
`

func writeProgressGuard(b *strings.Builder, edges []route, g *ProgressGuard) {
	var capacities, clauses []string
	for i, edge := range edges {
		capacities = append(capacities, fmt.Sprintf("((%d,%d),%d)", edge[0], edge[1], g.Slots[i]))
	}
	for _, clause := range g.Requirements {
		clauses = append(clauses, leanClause(clause))
	}
	fmt.Fprintf(b, "def proposedSlots : List (Route × Nat) := [%s]\n", strings.Join(capacities, ","))
	writeCeiling(b, g.Maximum)
	fmt.Fprintf(b, "def requirements : List (Reports.Clause initial.size) := [%s]\n", strings.Join(clauses, ","))
	b.WriteString(reportBase)
	b.WriteString("theorem proposedWidths : proposedSlots.all (fun (r,k) => decide (proposed r = k)) = true := by decide\n")
	b.WriteString(ceilingProof)
	b.WriteString(`theorem guardMatches : Reports.guard old proposed base (fun i => ceiling[i]) cut history = requirements := by decide
theorem everyAuthorization (lower : Fin initial.size → Nat) (credible : ∀ i, lower i ≤ ceiling[i]) :
    Reports.Authorized old proposed cut base lower ↔ Reports.permits requirements lower = true := by
  rw [← guardMatches]
  exact Reports.guard_iff reached base (fun i => ceiling[i]) lower history replay credible
#print axioms proposedWidths
#print axioms boundedReports
#print axioms everyAuthorization
`)
}

func optionalClause(clause []ProgressThreshold) string {
	if clause == nil {
		return "none"
	}
	return "some " + leanClause(clause)
}

func writeMonitor(b *strings.Builder, edges []route, m *CapacityMonitor, hasCeiling bool) {
	if !hasCeiling {
		writeCeiling(b, m.Maximum)
		b.WriteString(reportBase + ceilingProof)
	}
	b.WriteString("def published : Route → Reports.Monitor initial.size\n")
	for i, edge := range edges {
		row := m.Routes[i]
		depths := make([]string, len(row.Depths))
		for k, clause := range row.Depths {
			depths[k] = optionalClause(clause)
		}
		fmt.Fprintf(b, "  | (%d,%d) => ⟨[%s], %s⟩\n", edge[0], edge[1], strings.Join(depths, ","), optionalClause(row.Growth))
	}
	b.WriteString(`  | _ => ⟨[], none⟩
theorem monitorMatches : ∀ a b : Fin initial.size,
    Reports.buildMonitor old base (fun i => ceiling[i]) cut (history b) a b = published (a,b) := by decide
theorem everyWidth (lower : Fin initial.size → Nat) (credible : ∀ i, lower i ≤ ceiling[i]) (next : Capacity) :
    Reports.Authorized old next cut base lower ↔
      ∀ a b : Fin initial.size, ((published (a,b)).bounds lower).allows (old (a,b)) (next (a,b)) := by
  simpa only [monitorMatches] using Reports.all_widths reached base (fun i => ceiling[i]) lower history replay credible next
theorem oneWidth (lower : Fin initial.size → Nat) (credible : ∀ i, lower i ≤ ceiling[i]) (a b : Fin initial.size) (k : Nat) :
    Reports.Authorized old (Reports.onRoute old (a,b) k) cut base lower ↔
      (published (a,b)).accepts lower (old (a,b)) k = true := by
  obtain ⟨_,deferred⟩ := checked_schedule (replay b)
  have read := Reports.accepts_iff deferred.path base (fun i => ceiling[i]) lower credible a b k
  simpa only [monitorMatches] using (Reports.one_width reached base (fun i => ceiling[i]) lower history replay credible a b k).trans read.symm
#print axioms everyWidth
#print axioms oneWidth
`)
}
