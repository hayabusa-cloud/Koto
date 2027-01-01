// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

func leanAddresses(b *strings.Builder, values []int) {
	b.WriteByte('[')
	for i, n := range values {
		if i > 0 {
			b.WriteString(", ")
		}
		fmt.Fprint(b, n)
	}
	b.WriteByte(']')
}

// Check observations on each table independently. The partition checker
// then uses the actual phases or service cursors, never opaque class names.
func (r *Role) writeTable(b *strings.Builder, name, code string, layout *roleLayout) {
	if r.service == nil {
		phases := r.phases()
		if layout != nil {
			phases = representatives(layout, phases)
		}
		fmt.Fprintf(b, "def %sPhases : List Nat := ", name)
		leanAddresses(b, phases)
		fmt.Fprintf(b, `
theorem %[1]s_valid : aligned spec.word.length %[2]s %[1]sPhases = true := by decide +kernel
def %[1]s := turns %[2]s %[1]sPhases
`, name, code)
	} else {
		labels := r.serviceLabels()
		if layout != nil {
			labels = representatives(layout, labels)
		}
		fmt.Fprintf(b, "def %sImage : ServiceChange.Image := ⟨%s, [\n", name, code)
		writeServiceCursors(b, labels)
		fmt.Fprintf(b, `]⟩
theorem %[1]s_valid : ServiceChange.Certified contract spec.start.args %[1]sImage :=
  ⟨Contract.transition replies successor, Contract.sound laws, by decide +kernel⟩
def %[1]s := serviceTable %[1]sImage
`, name)
	}
	fmt.Fprintf(b, "#print axioms %s_valid\n", name)
}

func (r *Role) writeCompact(b *strings.Builder) {
	full := r.layout.full
	b.WriteString("namespace Sharing\nopen Koto.RoleCompact\ndef original : Koto.Branch.Code := ")
	b.WriteString(full.Program.LeanCode(full.Code))
	b.WriteString("\ndef calls : Entries := ")
	full.writeEntries(b)
	b.WriteString(`
theorem original_checked : Koto.Role.check spec original calls = true := by decide +kernel
#print axioms original_checked
`)
	full.writeTable(b, "expanded", "original", nil)
	full.writeTable(b, "packed", "code", r.layout)
	b.WriteString("def projection : Koto.RoleCompact.Map := ⟨expanded, packed, ")
	leanAddresses(b, r.layout.ids)
	fmt.Fprintf(b, `⟩
theorem certified : projection.check %d = true := by decide +kernel
theorem all_calls : calls.map (fun e => (e.1, projection.addr e.2)) = entries := by decide +kernel
theorem exact_classes {i j} (hi : i < original.length) (hj : j < original.length) :
    projection.addr i = projection.addr j ↔ expanded.view.Same i j :=
  projection.exact_iff certified hi hj
theorem all_polls {i} (hi : i < original.length) (qs : List Poll) :
    ∃ ops k, run (target original) i qs = some (ops, k) ∧
      run (target code) (projection.addr i) qs = some (ops, projection.addr k) ∧
      k < original.length ∧ expanded.observe k = packed.observe (projection.addr k) :=
  projection.history certified hi qs
theorem same_owner {events pc loans h}
    (ran : Koto.Installed.drive (Koto.EndpointTarget.table code) slots 0 events = some pc)
    (owner : Koto.Installed.replay loans (Execution.initial spec) events = some h) :
    ∃ k, projection.addr k = pc ∧ Execution.Result spec original calls slots loans events k h ∧
      Execution.Result spec code entries slots loans events pc h :=
  projection.installed certified original_checked checked schema ran owner
theorem reuse (extra : Koto.Kernel.View Nat) :
    (expanded.view.link extra).Keeps projection.conversion ↔ extra.Stable expanded.view.Same :=
  projection.reuse_iff certified extra
#print axioms certified
#print axioms all_calls
#print axioms exact_classes
#print axioms all_polls
#print axioms same_owner
#print axioms reuse
end Sharing
`, r.layout.depth)
}
