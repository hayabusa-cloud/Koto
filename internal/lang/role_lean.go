// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

// Emit the open, normalized source separately from the specialized graph.
// Authored names enter the certificate only as data.
func (e *bitExpr) lean(b *strings.Builder) {
	switch e.op {
	case "ite":
		b.WriteString("(.ite ")
		e.test.lean(b)
		b.WriteByte(' ')
		e.yes.lean(b)
		b.WriteByte(' ')
		e.no.lean(b)
		b.WriteByte(')')
	case "slot":
		fmt.Fprintf(b, "(.slot %d)", e.index)
	default:
		fmt.Fprintf(b, "(.lit %s)", e.op)
	}
}

func leanBits(b *strings.Builder, exprs []*bitExpr) {
	b.WriteByte('[')
	for i, e := range exprs {
		if i > 0 {
			b.WriteString(", ")
		}
		e.lean(b)
	}
	b.WriteByte(']')
}

// Keep the independent contract separate from the transition under test.
// The shape proof ties the latter to the actual normalized source.
func (r *Role) writeReductions(b *strings.Builder) {
	for i, d := range r.reductions {
		fmt.Fprintf(b, "def before%d : List Expr := ", i)
		leanBits(b, d.before)
		fmt.Fprintf(b, "\ndef after%d : List Expr := ", i)
		leanBits(b, d.after)
		fmt.Fprintf(b, `
theorem reduction%[1]d : ∀ bs : Bits, bs.length = %[2]d →
    before%[1]d.map (Expr.eval bs) = after%[1]d.map (Expr.eval bs) :=
  (Reduction.agree_iff _ _ _).mp (by decide +kernel)
#print axioms reduction%[1]d
theorem size%[1]d : Reduction.NoLarger %[2]d before%[1]d after%[1]d :=
  (Reduction.check_iff _ _ _).mp (by decide +kernel)
#print axioms size%[1]d
`, i, d.width)
	}
	b.WriteString("def rewrites : List Koto.Role.Text.Rewrite := [")
	for i, d := range r.reductions {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(b, "⟨%d, before%d, after%d⟩", d.width, i, i)
	}
	b.WriteString("]\n")
}

func (r *Role) writeContracts(b *strings.Builder) {
	r.writeReductions(b)
	s := r.service
	if s == nil {
		return
	}
	s.writeContract(b)
	b.WriteString("def replies : List Expr := ")
	leanBits(b, s.step.result.bits[:s.reply.width])
	b.WriteString("\ndef successor : List Expr := ")
	leanBits(b, s.step.result.bits[s.reply.width:])
	b.WriteString(`
theorem laws : contract.accepts replies successor = true := by decide +kernel
theorem service : contract.Implements spec.start.args code :=
  Contract.implements (s := spec) laws rfl rfl checked
#print axioms laws
#print axioms service
`)
}

func (s *service) writeContract(b *strings.Builder) {
	fmt.Fprintf(b, "def contract : Contract := ⟨%d, %d, %d, ", s.state.width, s.input.width, s.reply.width)
	leanBits(b, s.laws)
	b.WriteString("⟩\n")
}

// Only the reference contract and initial bits enter the proof. No trace
// or implementation of the reference service is needed.
func (required *Role) writeReference(b *strings.Builder) {
	b.WriteString("namespace Required\n")
	b.WriteString("def witness : ByteArray := ")
	WriteSourceBytes(b, required.Source)
	b.WriteByte('\n')
	required.writeReductions(b)
	required.service.writeContract(b)
	b.WriteString("def initial : Key := ")
	required.entries[0].leanKey(b)
	fmt.Fprintf(b, "\n#guard ((Koto.Role.Text.document witness %s rewrites).map (fun d => (d.spec.start,d.contract))) = some (initial,some contract)\n", required.Program.hostOffset())
}

func (required *Role) writeRequirement(b *strings.Builder) {
	required.writeReference(b)
	b.WriteString(`
theorem accepted : Required.contract.accepts Candidate.replies Candidate.successor = true :=
  by decide +kernel
theorem conforms : Required.contract.Implements initial.args Candidate.code :=
  Contract.implements (s := Candidate.spec) accepted rfl rfl Candidate.checked
#print axioms conforms
end Required
`)
}

func (n *roleBody) lean(b *strings.Builder) {
	if n.op == "finish" {
		b.WriteString(".finish")
		return
	}
	fmt.Fprintf(b, "(.%s ", n.op)
	if n.op == "become" {
		fmt.Fprintf(b, "%d ", n.call.label)
		leanBits(b, flatten(n.call.args))
		b.WriteByte(')')
		return
	}
	if n.bit != nil {
		n.bit.lean(b)
		b.WriteByte(' ')
	}
	n.next.lean(b)
	if n.no != nil {
		b.WriteByte(' ')
		n.no.lean(b)
	}
	b.WriteByte(')')
}

func (e roleEntry) leanKey(b *strings.Builder) {
	fmt.Fprintf(b, "⟨%d, ", e.label)
	leanValues(b, e.args)
	b.WriteString("⟩")
}

func leanValues(b *strings.Builder, bits []bool) {
	b.WriteByte('[')
	for i, v := range bits {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprint(b, v)
	}
	b.WriteByte(']')
}

func (r *Role) writeEntries(b *strings.Builder) {
	b.WriteByte('[')
	for i, e := range r.entries {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString("⟨")
		e.leanKey(b)
		fmt.Fprintf(b, ", %d⟩", e.pc)
	}
	b.WriteByte(']')
}

func (r *Role) writeFacts(b *strings.Builder, namespace string, code []Instruction) {
	fmt.Fprintf(b, "namespace %s\ndef spec : Spec := ⟨[\n", namespace)
	for i, d := range r.states {
		if i != 0 {
			b.WriteString(",\n")
		}
		fmt.Fprintf(b, "  ⟨%d, ", d.width)
		d.invariant.lean(b)
		b.WriteString(", ")
		d.body.lean(b)
		b.WriteString("⟩")
	}
	b.WriteString("], [")
	for i, m := range r.word {
		for j := range m.kind.width {
			if i != 0 || j != 0 {
				b.WriteString(", ")
			}
			fmt.Fprint(b, m.send)
		}
	}
	b.WriteString("], [")
	for i, res := range r.Program.Resources {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString(LeanResource(res))
	}
	b.WriteString("], ")
	r.entries[0].leanKey(b)
	b.WriteString("⟩\ndef entries : Entries := ")
	r.writeEntries(b)
	b.WriteString("\ndef code : Koto.Branch.Code := ")
	b.WriteString(r.Program.LeanCode(code))
	b.WriteString("\ndef witness : ByteArray := ")
	WriteSourceBytes(b, r.Source)
	b.WriteByte('\n')
	writeSlotSchema(b, "spec.owned")
	fmt.Fprintf(b, `theorem checked : check spec code entries = true := by decide +kernel
theorem every_prefix (qs : List Poll) :
    ∃ ops next dst, run (source spec) (.again spec.start) qs = some (ops, next) ∧
      run (target code) 0 qs = some (ops, dst) ∧ fits code entries dst next = true :=
  preserves checked qs
theorem silent_steps : Recursive.budget spec = %[1]d := by decide +kernel
theorem silent_limit (loans : Koto.Lifetime.Loans) (k : Nat) :
    Koto.Observation.Distributed (Recursive.fixed spec (Recursive.keys entries) loans)
      (Recursive.entry spec (Recursive.keys entries)) Recursive.projection (Recursive.Storage code) k ↔
        %[1]d ≤ k := by
  rw [← silent_steps]
  exact Recursive.budget_iff checked schema loans k
theorem decomposition (loans : Koto.Lifetime.Loans) :
    Koto.Observation.Distributed (Recursive.fixed spec (Recursive.keys entries) loans)
      (Recursive.entry spec (Recursive.keys entries)) Recursive.projection (Recursive.Storage code) %[1]d :=
  (silent_limit loans _).mpr (Nat.le_refl _)
#print axioms checked
#print axioms every_prefix
#print axioms silent_steps
#print axioms silent_limit
#print axioms decomposition
`, r.MaxSilent)
	r.writeContracts(b)
	contract := "none"
	if r.service != nil {
		contract = "some contract"
	}
	fmt.Fprintf(b, "def reserved : List String := %s\n", r.Program.leanResourceNames())
	fmt.Fprintf(b, "#guard Koto.Role.Text.derive witness %s rewrites code entries = some ⟨%s, reserved, spec, %s⟩\n",
		r.Program.hostOffset(), LeanName(r.Name), contract)
	fmt.Fprintf(b, "end %s\n", namespace)
}

const roleHeader = `import Proof.RoleText
import Proof.RoleMinimum
open Koto.Role
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
`

// WriteRoleFacts assigns a generated namespace to a member of a closed link.
func (r *Role) WriteRoleFacts(b *strings.Builder, index int) {
	r.writeFacts(b, fmt.Sprintf("Member%d", index), r.Code)
}

// Certificate checks a direct source, an image, or the graph independently
// recovered from a Go artifact. Rendering reads the checked graph in Lean.
func (r *Role) Certificate(code []Instruction, image, render bool) string {
	var b strings.Builder
	if r.layout != nil {
		b.WriteString("import Proof.RoleCompact\n")
	}
	if render {
		b.WriteString("import Proof.EndpointReceipt\n")
	}
	b.WriteString(roleHeader)
	entry := "main"
	if r.required == nil {
		r.writeFacts(&b, "Recurring", code)
		b.WriteString("open Recurring\n")
	} else {
		r.writeFacts(&b, "Candidate", code)
		r.required.writeRequirement(&b)
		b.WriteString("open Candidate\n")
		entry = "Candidate.replay"
	}
	// A client can import both proofs. The original owns the root names
	// for the sharing proof and the driver theorem.
	scopeProofs := r.required != nil && (r.layout != nil || render)
	if scopeProofs {
		b.WriteString("namespace Candidate\n")
	}
	if r.layout != nil {
		r.writeCompact(&b)
	}
	if render {
		b.WriteString(`theorem driver_history {ext bytes events pc loans h}
    (made : Koto.EndpointRender.render ext code = .ok bytes)
    (ran : Koto.EndpointHost.execute ext code.length bytes slots 0 events = some pc)
    (owner : Koto.Installed.replay loans (Execution.initial spec) events = some h) :
    Execution.Result spec code entries slots loans events pc h :=
  Koto.EndpointHost.recurring made checked schema ran owner
#print axioms driver_history
`)
	}
	if scopeProofs {
		b.WriteString("end Candidate\n")
	}
	switch {
	case render && image:
		fmt.Fprintf(&b, "def %s := Koto.EndpointReceipt.replay witness code Koto.EndpointRender.replay\n", entry)
	case render:
		fmt.Fprintf(&b, "def %s := Koto.EndpointReceipt.replay witness code Koto.EndpointRender.replaySource\n", entry)
	case image:
		fmt.Fprintf(&b, "def %s := Koto.EndpointImage.replay witness code\n", entry)
	}
	return b.String()
}
