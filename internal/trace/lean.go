// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func leanKey(q Key) string { return fmt.Sprintf("⟨%d, %d⟩", q.Token, q.Generation) }

func list[T any](values []T, encode func(T) string) string {
	items := make([]string, len(values))
	for i, value := range values {
		items[i] = encode(value)
	}
	return "[" + strings.Join(items, ", ") + "]"
}

func writeFrontier(b *strings.Builder, p lang.Program, rows []ReleaseRow, branching bool) {
	table := list(rows, func(row ReleaseRow) string {
		slots := list(row.Slots, func(i int) string { return lang.LeanResource(p.Resources[i]) })
		return fmt.Sprintf("(%s, %s)", leanKey(row.Key), slots)
	})
	state, machine, theorem := "(BranchExecution.embedState finalState)", "Execution", "sequence_execution"
	derive, accepted := "after_sequence", "Certificate.accepted"
	if branching {
		state, machine, theorem = "finalState", "BranchExecution", "snapshot_execution"
		derive, accepted = "after_run", "BranchCertificate.accepted"
	}
	fmt.Fprintf(b, "def releaseTable : List (Lifetime.Key × List Sequence.Resource) := %s\n", table)
	fmt.Fprintf(b, "theorem checked_table : LoanFrontier.snapshot loans %s = releaseTable := by decide\n", state)
	fmt.Fprintf(b, "theorem resumed (future : List %s.Event) :\n", machine)
	fmt.Fprintf(b, "    %s.execute (LoanFrontier.install releaseTable finalState.lifetime.issued loans) finalState future =\n", machine)
	fmt.Fprintf(b, "    %s.execute loans finalState future := by\n", machine)
	fmt.Fprintf(b, "  rw [← checked_table]; exact LoanFrontier.%s loans finalState future\n", theorem)
	b.WriteString("#print axioms checked_table\n#print axioms resumed\n")
	b.WriteString("theorem replacement_exact (other : Lifetime.Loans) (body : Branch.Program)\n")
	b.WriteString("    (fresh : ∀ k, k ∉ finalState.lifetime.issued → loans k = other k) :\n")
	fmt.Fprintf(b, "    HandoffObservation.check loans other finalState.lifetime %s.source.program body = true ↔\n", state)
	fmt.Fprintf(b, "      HandoffObservation.Equivalent loans other finalState.source.state finalState.lifetime %s.source.program body :=\n", state)
	fmt.Fprintf(b, "  HandoffObservation.%s (entry := ⟨_,_⟩) %s (%s.execute_iff.mp replay) body fresh\n", derive, accepted, machine)
	b.WriteString("#print axioms replacement_exact\n")
}

func certificate(endpoint lang.Endpoint, out lang.Residual, requests []request, loans map[Key][]lang.Resource, events []string, state ledger, result Result) string {
	p := endpoint.Program
	var b strings.Builder
	b.WriteString(lang.Certificate(endpoint, out, p.Actions))
	b.WriteString("namespace Koto.TraceCertificate\n")
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	variable := "q"
	if len(requests) == 0 {
		variable = "_"
	}
	fmt.Fprintf(&b, "def loans : Lifetime.Loans := fun %s => ", variable)
	for _, q := range requests {
		fmt.Fprintf(&b, "if q = %s then %s else ", leanKey(q.Key), list(loans[q.Key], lang.LeanResource))
	}
	b.WriteString("[]\n")
	fmt.Fprintf(&b, "def events : List Execution.Event := [%s]\n", strings.Join(events, ", "))
	suffix := p
	suffix.Actions = p.Actions[result.Position:]
	fmt.Fprintf(&b, "def finalState : Execution.State := ⟨⟨%s, %s⟩,\n", suffix.LeanProgram(), lang.LeanState(result.Residual.Resources, result.Residual.Session, result.Residual.HasSession))
	fmt.Fprintf(&b, "  { issued := %s, live := %s, results := %s, cancellations := %s, retired := %s }⟩\n",
		list(state.issued, leanKey), list(state.live, leanKey), list(state.results, leanKey), list(state.cancellations, leanKey), list(state.retired, lang.LeanResource))
	b.WriteString(`theorem replay : Execution.execute loans ⟨⟨Certificate.program, Certificate.initial⟩, {}⟩ events = some finalState := by decide
theorem safe : finalState.source.state.WF ∧
    Typed finalState.source.program finalState.source.state Certificate.expected ∧
    Lifetime.Safe loans finalState.lifetime ∧ Lifetime.WellFormed finalState.lifetime ∧
    Execution.Owned loans finalState :=
  Execution.checked_execution_preserves Certificate.accepted (Execution.execute_iff.mp replay)
theorem lowered : ∃ target, MachineRun (start Certificate.program Certificate.initial)
    (events.flatMap Execution.Event.observations) target ∧ target.view = finalState.source :=
  Execution.Run.lowered (Execution.execute_iff.mp replay)
#print axioms replay
#print axioms safe
#print axioms lowered
`)
	fmt.Fprintf(&b, "theorem poll_counts : (events.flatMap Execution.Event.observations).length = %d ∧\n", result.Polls)
	fmt.Fprintf(&b, "    ((events.flatMap Execution.Event.observations).filter (fun o => o.control != .ok)).length = %d := by decide\n", result.Noncommitting)
	b.WriteString("#print axioms poll_counts\n")
	if budget := result.Budget; budget != nil {
		fmt.Fprintf(&b, "theorem budget_checked : pollBudget %d %d (events.flatMap Execution.Event.observations) = some %d := by decide\n", budget.MaxNoncommitting, budget.MaxNoncommitting, budget.RemainingCredit)
		fmt.Fprintf(&b, "theorem budget_values : pollPotential %d Certificate.program.actions %d = %s ∧\n", budget.MaxNoncommitting, budget.MaxNoncommitting, budget.AttemptBound)
		fmt.Fprintf(&b, "    pollPotential %d finalState.source.program.actions %d = %s := by decide\n", budget.MaxNoncommitting, budget.RemainingCredit, budget.RemainingAttemptBound)
		fmt.Fprintf(&b, "theorem budget_bound : (events.flatMap Execution.Event.observations).length + %s ≤ %s := by\n", budget.RemainingAttemptBound, budget.AttemptBound)
		b.WriteString(`  have bound := (Execution.execute_iff.mp replay).source_run.poll_potential budget_checked (Nat.le_refl _)
  simpa only [budget_values.1, budget_values.2] using bound
#print axioms budget_checked
#print axioms budget_values
#print axioms budget_bound
`)
	}
	writeFrontier(&b, p, result.ReleaseFrontier, false)
	writeCutover(&b, result.Cutover, result.Budget, false)
	writeCaptures(&b, result.Captures, "Execution")
	writeAdmission(&b, result.Admission, "Execution")
	b.WriteString("end Koto.TraceCertificate\n")
	return b.String()
}
