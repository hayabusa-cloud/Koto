// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

// Emit the open, normalized source separately from the specialized graph.
// No source-controlled name occurs in the Lean term.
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

func (n *roleBody) lean(b *strings.Builder) {
	if n.op == "finish" {
		b.WriteString(".finish")
		return
	}
	fmt.Fprintf(b, "(.%s ", n.op)
	if n.op == "become" {
		fmt.Fprintf(b, "%d [", n.call.label)
		for i, e := range flatten(n.call.args) {
			if i != 0 {
				b.WriteString(", ")
			}
			e.lean(b)
		}
		b.WriteString("])")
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
	fmt.Fprintf(b, "⟨%d, [", e.label)
	for i, v := range e.args {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprint(b, v)
	}
	b.WriteString("]⟩")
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
	b.WriteString("⟩\ndef entries : Entries := [")
	for i, e := range r.entries {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString("⟨")
		e.leanKey(b)
		fmt.Fprintf(b, ", %d⟩", e.pc)
	}
	b.WriteString("]\ndef code : Koto.Branch.Code := ")
	b.WriteString(r.Program.LeanCode(code))
	b.WriteString("\ndef witness : ByteArray := ")
	WriteSourceBytes(b, r.Source)
	b.WriteString(`
theorem checked : check spec code entries = true := by decide +kernel
theorem every_prefix (qs : List Poll) :
    ∃ ops next dst, run (source spec) (.again spec.start) qs = some (ops, next) ∧
      run (target code) 0 qs = some (ops, dst) ∧ fits code entries dst next = true :=
  preserves checked qs
#print axioms checked
#print axioms every_prefix
`)
	fmt.Fprintf(b, "end %s\n", namespace)
}

const roleHeader = `import Proof.Role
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
	b.WriteString(roleHeader)
	r.writeFacts(&b, "Recurring", code)
	b.WriteString("open Recurring\n")
	switch {
	case render && image:
		b.WriteString("def main := Koto.EndpointRender.replay witness code\n")
	case render:
		b.WriteString("def main := Koto.EndpointRender.replaySource witness code\n")
	case image:
		b.WriteString("def main := Koto.EndpointImage.replay witness code\n")
	}
	return b.String()
}
