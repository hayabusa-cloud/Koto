// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func writeEvents(b *strings.Builder, requests []request, loans map[Key][]lang.Resource, events []string) {
	variable := "q"
	if len(requests) == 0 {
		variable = "_"
	}
	fmt.Fprintf(b, "def loans : Lifetime.Loans := fun %s => ", variable)
	for _, q := range requests {
		fmt.Fprintf(b, "if q = %s then %s else ", leanKey(q.Key), list(loans[q.Key], lang.LeanResource))
	}
	b.WriteString("[]\n")
	fmt.Fprintf(b, "def events : List BranchExecution.Event := [%s]\n", strings.Join(events, ", "))
}

func branchCertificate(endpoint lang.Endpoint, cursor *sourceCursor, out lang.BranchResult, requests []request, loans map[Key][]lang.Resource, events []string, state ledger, result Result, decision bool) string {
	var b strings.Builder
	p := endpoint.Program
	if endpoint.Image != nil && !decision {
		b.WriteString(lang.ImageCertificate(endpoint, cursor.tree, out, cursor.code))
	} else {
		b.WriteString(lang.BranchCertificate(endpoint, cursor.tree, out, cursor.code))
	}
	b.WriteString("namespace Koto.BranchTraceCertificate\n")
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	writeEvents(&b, requests, loans, events)
	fmt.Fprintf(&b, "def finalState : BranchExecution.State := ⟨⟨%s, %s⟩,\n", p.LeanTree(cursor.current), lang.LeanState(result.Residual.Resources, result.Residual.Session, result.Residual.HasSession))
	fmt.Fprintf(&b, "  { issued := %s, live := %s, results := %s, cancellations := %s, retired := %s }⟩\n",
		list(state.issued, leanKey), list(state.live, leanKey), list(state.results, leanKey), list(state.cancellations, leanKey), list(state.retired, lang.LeanResource))
	fmt.Fprintf(&b, "def finalMachine : Branch.Machine := ⟨%d, finalState.source.state⟩\n", result.Position)
	b.WriteString(`def replies := events.flatMap BranchExecution.Event.replies
def observations := replies.map Branch.Reply.observation
theorem replay : BranchExecution.execute loans ⟨⟨BranchCertificate.program, BranchCertificate.initial⟩, {}⟩ events = some finalState := by decide
theorem safe : finalState.source.state.WF ∧
    Branch.Typed finalState.source.program finalState.source.state BranchCertificate.expected ∧
    Lifetime.Safe loans finalState.lifetime ∧ Lifetime.WellFormed finalState.lifetime ∧
    BranchExecution.Owned loans finalState :=
  BranchExecution.checked_execution_preserves BranchCertificate.accepted (BranchExecution.execute_iff.mp replay)
theorem graph_replay : Branch.machineExecute BranchCertificate.target ⟨0, BranchCertificate.initial⟩ replies = some finalMachine := by decide
theorem lowered : Branch.MachineRun BranchCertificate.target ⟨0, BranchCertificate.initial⟩ replies finalMachine :=
  Branch.machineExecute_iff.mp graph_replay
theorem recorded :
    Kernel.Recorded loans BranchCertificate.slots BranchCertificate.expected BranchCertificate.target 0
      (Installed.start BranchCertificate.program BranchCertificate.initial) events finalState finalMachine.position :=
  Kernel.recorded ⟨BranchCertificate.accepted, BranchCertificate.schema,
      Branch.matchCode_sound BranchCertificate.represented⟩
    (BranchExecution.execute_iff.mp replay) lowered
theorem release_kinds (alt : Installed.Slots) :
    Installed.SamePlans BranchCertificate.target finalMachine.position BranchCertificate.slots alt ↔
      Installed.Covers alt finalState.source.state.owned BranchCertificate.expected.state.owned :=
  Installed.release_iff recorded.2.2.2.1 alt
theorem source_run : ∃ rest env, Surface.Run ⟨BranchCertificate.source, [], BranchCertificate.initial⟩ replies
    ⟨rest, env, finalState.source.state⟩ ∧ Surface.Specializes rest env finalState.source.program :=
  Surface.Specializes.source_run (BranchExecution.execute_iff.mp replay).source_run
    (Surface.specialize_sound BranchCertificate.specialized)
def sourceStart : Surface.Config := ⟨BranchCertificate.source, [], BranchCertificate.initial⟩
private def recovery := Surface.restore (Surface.recorded (c := sourceStart)
  (reserved := BranchCertificate.reserved) (Surface.check_iff.mp BranchCertificate.source_accepted)
  (Surface.specialize_sound BranchCertificate.specialized)
  (BranchExecution.execute_iff.mp replay) recorded.2.2.2.1)
def checkpoint := recovery.val
theorem source_checkpoint :
    Surface.Restored BranchCertificate.reserved BranchCertificate.expected BranchCertificate.slots
      sourceStart events finalState ⟨BranchCertificate.target,finalMachine.position⟩ checkpoint :=
  recovery.property
def acceptsEdit := Surface.acceptsEdit BranchCertificate.reserved BranchCertificate.expected checkpoint
#print axioms replay
#print axioms safe
#print axioms graph_replay
#print axioms lowered
#print axioms recorded
#print axioms release_kinds
#print axioms source_run
#print axioms source_checkpoint
`)
	fmt.Fprintf(&b, "theorem completion : (finalState.source.program.depth == 0) = %t ∧ finalState.lifetime.live.isEmpty = %t := by decide\n", result.SourceDone, result.RequestsDrained)
	b.WriteString("#print axioms completion\n")
	if result.Returned != nil {
		fmt.Fprintf(&b, "theorem returned : finalState.source.program = %s := by decide\n", p.LeanTree(cursor.current))
		b.WriteString(`#print axioms returned
theorem source_return : ∃ rest env v, Surface.Run ⟨BranchCertificate.source, [], BranchCertificate.initial⟩ replies
    ⟨rest, env, finalState.source.state⟩ ∧ Surface.Returns rest env v ∧ finalState.source.program = .pure v := by
  obtain ⟨rest, env, run, related⟩ := source_run
  rw [returned] at related
  exact ⟨rest, env, _, run, related.source_return, returned⟩
#print axioms source_return
`)
	}
	fmt.Fprintf(&b, "theorem poll_counts : replies.length = %d ∧\n", result.Polls)
	fmt.Fprintf(&b, "    (observations.filter (fun o => o.control != .ok)).length = %d := by decide\n", result.Noncommitting)
	b.WriteString("#print axioms poll_counts\n")
	if budget := result.Budget; budget != nil {
		fmt.Fprintf(&b, "theorem budget_checked : Sequence.pollBudget %d %d observations = some %d := by decide\n", budget.MaxNoncommitting, budget.MaxNoncommitting, budget.RemainingCredit)
		fmt.Fprintf(&b, "theorem budget_values : Sequence.pollPotential %d BranchCertificate.program.depth %d = %s ∧\n", budget.MaxNoncommitting, budget.MaxNoncommitting, budget.AttemptBound)
		fmt.Fprintf(&b, "    Sequence.pollPotential %d finalState.source.program.depth %d = %s := by decide\n", budget.MaxNoncommitting, budget.RemainingCredit, budget.RemainingAttemptBound)
		fmt.Fprintf(&b, "theorem budget_bound : replies.length + %s ≤ %s := by\n", budget.RemainingAttemptBound, budget.AttemptBound)
		b.WriteString(`  have bound := (BranchExecution.execute_iff.mp replay).source_run.poll_potential budget_checked (Nat.le_refl _)
  simpa only [replies, budget_values.1, budget_values.2] using bound
#print axioms budget_checked
#print axioms budget_values
#print axioms budget_bound
`)
	}
	writeFrontier(&b, p, result.ReleaseFrontier, true)
	writeCutover(&b, result.Cutover, result.Budget, true)
	writeCaptures(&b, result.Captures, "BranchExecution")
	writeAdmission(&b, result.Admission, "BranchExecution")
	b.WriteString("end Koto.BranchTraceCertificate\n")
	return b.String()
}
