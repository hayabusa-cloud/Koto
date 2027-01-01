// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// The same replay checks the installed image, proposed body and optional
// policy. Neither proposal supplies evidence about the recorded execution.
func decisionCertificate(endpoint lang.Endpoint, result Result, policy *retryPolicy, edit []byte, editPath string) (string, error) {
	var b strings.Builder
	if edit != nil {
		body, err := endpoint.Program.ParseContinuation(editPath, bytes.NewReader(edit))
		if err != nil {
			return "", fmt.Errorf("%w: %w", ErrEditSyntax, err)
		}
		writeEdit(&b, body)
	}
	var explanation string
	if policy != nil {
		explanation = policy.writeCertificate(&b, result)
	}
	b.WriteString("def main (args : List String) : IO UInt32 := do\n")
	if endpoint.Image != nil {
		b.WriteString("  let image :: args := args | throw <| IO.userError \"supply the endpoint image first\"\n")
		b.WriteString("  let _ ← Koto.EndpointImage.replay ")
		lang.WriteSourceBytes(&b, endpoint.Source)
		b.WriteString(" Koto.BranchCertificate.target [image]\n")
	}
	if edit != nil {
		b.WriteString("  let path :: args := args | throw <| IO.userError \"supply the proposed continuation\"\n")
		b.WriteString("  Koto.EndpointImage.checkSource ")
		lang.WriteSourceBytes(&b, string(edit))
		b.WriteString(" path\n  let edit := Koto.BranchTraceCertificate.editReport\n")
	}
	if policy == nil {
		b.WriteString("  Koto.EditReport.replay edit args\n")
	} else {
		fmt.Fprintf(&b, "  Koto.RetryRequest.replayExplained graph entry maximum retryCredit %s args", explanation)
		if edit != nil {
			b.WriteString(" (fun policy => Lean.Json.mkObj [(\"edit\",edit),(\"retry_policy\",policy)])")
		}
		b.WriteByte('\n')
	}
	return b.String(), nil
}

func writeEdit(b *strings.Builder, body lang.Program) {
	b.WriteString(`namespace Koto.BranchTraceCertificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def proposal : Surface.Program := `)
	b.WriteString(body.LeanSurface())
	b.WriteString(`
def editDecision := Surface.diagnose BranchCertificate.reserved BranchCertificate.expected
  checkpoint loans finalState.lifetime proposal
theorem edit_checked :
    editDecision.Spec BranchCertificate.reserved BranchCertificate.expected
      checkpoint loans finalState.lifetime proposal := by
  have available := LoanFrontier.reachable_available (BranchExecution.execute_iff.mp replay)
    (Surface.check_iff.mp BranchCertificate.source_accepted).1 (by intro r _; simp)
  have fresh : EndpointBehavior.Fresh checkpoint.state finalState.lifetime := by
    rw [source_checkpoint.state]
    exact available.2
  exact Surface.diagnose_spec source_checkpoint.checked fresh safe.2.2.2.1.2.1 loans proposal
theorem edit_reuses_instruction :
    editDecision = .keep ↔
      Surface.Typed BranchCertificate.reserved (Surface.scope checkpoint.env)
        proposal checkpoint.state BranchCertificate.expected ∧
      Surface.Local BranchCertificate.reserved BranchCertificate.expected
        (Surface.edited checkpoint proposal) ∧
      Surface.Cut BranchCertificate.slots BranchCertificate.expected
        (Surface.edited checkpoint proposal) finalState.lifetime
        ⟨BranchCertificate.target,finalMachine.position⟩ :=
  edit_checked.keep_iff.trans (source_checkpoint.cut.edit_iff source_checkpoint.checked)
def editReport := EditReport.report BranchCertificate.reserved BranchCertificate.expected editDecision
#print axioms edit_checked
#print axioms edit_reuses_instruction
end Koto.BranchTraceCertificate
`)
}
