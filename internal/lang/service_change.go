// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"slices"
	"strings"
)

// A label lives in the certificate only. After the last input bit commits,
// the output suffix and successor replace the request and starting state.
type serviceCursor struct {
	writing     bool
	bits, state []bool
}

// Name only the accepted input prefix or unsent reply suffix. A cut
// inside an enum leaves too few bits to name a case.
func (r *Role) serviceObligation(c serviceCursor) string {
	state := describeFields(r.service.step.params[:1], c.state)
	if len(c.bits) == 0 {
		return "awaiting " + r.service.input.name + " with state " + state
	}
	if c.writing {
		reply := r.service.reply
		fields := reply.describeWire(reply.width-len(c.bits), c.bits)
		return "pending " + fields + " with next state " + state
	}
	fields := r.service.input.describeWire(0, c.bits)
	return "received " + fields + " with state " + state
}

// lower reserves every entry before expanding its turn. All other edges
// within that turn go forward. Lean checks both successors at every address.
func (r *Role) serviceLabels() []serviceCursor {
	if r.layout != nil {
		return representatives(r.layout, r.layout.full.serviceLabels())
	}
	labels := make([]serviceCursor, len(r.Code))
	for _, e := range r.entries {
		labels[e.pc].state = e.args
	}
	s := r.service
	for pc, row := range r.Code {
		c := labels[pc]
		if c.writing {
			if len(c.bits) > 1 {
				labels[row.Next] = serviceCursor{true, c.bits[1:], c.state}
			}
			continue
		}
		for _, bit := range []bool{true, false} {
			dst := row.Next
			if !bit {
				dst = row.No
			}
			input := append(slices.Clip(c.bits), bit)
			if len(input) < s.input.width {
				labels[dst] = serviceCursor{false, input, c.state}
				continue
			}
			env := slices.Concat(c.state, input)
			result := make([]bool, len(s.step.result.bits))
			for i, expr := range s.step.result.bits {
				result[i] = expr.eval(env)
			}
			labels[dst] = serviceCursor{true, result[:s.reply.width], result[s.reply.width:]}
		}
	}
	return labels
}

func writeServiceCursors(b *strings.Builder, labels []serviceCursor) {
	for i, c := range labels {
		if i != 0 {
			b.WriteString(",\n")
		}
		if c.writing {
			b.WriteString("  .writing ")
			leanValues(b, c.bits)
			b.WriteByte(' ')
			leanValues(b, c.state)
		} else {
			b.WriteString("  .reading ")
			leanValues(b, c.state)
			b.WriteByte(' ')
			leanValues(b, c.bits)
		}
	}
}

func writeServiceImage(b *strings.Builder, name string, labels []serviceCursor) {
	fmt.Fprintf(b, "namespace %s\ndef layout : ServiceChange.Image := ⟨code, [\n", name)
	writeServiceCursors(b, labels)
	b.WriteString(`]⟩
theorem valid : ServiceChange.Certified Required.contract Required.initial.args layout :=
  ⟨Contract.transition replies successor, Contract.sound (by decide +kernel), by decide +kernel⟩
#print axioms valid
`)
	fmt.Fprintf(b, "end %s\n", name)
}

// ServiceRelocation allows future decisions to change under a fixed contract.
// Only a single-address request proposes a destination. Lean derives the table.
func (r *Role) ServiceRelocation(next, required *Role, pc int) (int, string, error) {
	if _, err := r.WithContract(required); err != nil {
		return 0, "", fmt.Errorf("old service: %w", err)
	}
	if _, err := next.WithContract(required); err != nil {
		return 0, "", fmt.Errorf("new service: %w", err)
	}
	if pc >= len(r.Code) {
		return 0, "", fmt.Errorf("old address %d is outside the service", pc)
	}
	old, revised := r.serviceLabels(), next.serviceLabels()
	dst := 0
	if pc >= 0 {
		c := old[pc]
		dst = slices.IndexFunc(revised, func(d serviceCursor) bool {
			return c.writing == d.writing && slices.Equal(c.bits, d.bits) && slices.Equal(c.state, d.state)
		})
		if dst < 0 {
			return 0, "", fmt.Errorf("no match for service address %d (%s)", pc, r.serviceObligation(c))
		}
	}
	var b strings.Builder
	b.WriteString("import Proof.Artifact\nimport Proof.ServiceChange\n" + roleHeader)
	r.writeFacts(&b, "Old", r.Code)
	next.writeFacts(&b, "New", next.Code)
	required.writeReference(&b)
	b.WriteString("\ndef witness : ByteArray := ")
	WriteSourceBytes(&b, required.Source)
	b.WriteString("\nend Required\n")
	writeServiceImage(&b, "Old", old)
	writeServiceImage(&b, "New", revised)
	b.WriteString(`open Koto.Role.ServiceChange
def rows := table Old.layout New.layout
theorem safe {i j : Nat} {x} (atPC : Old.layout.labels[i]? = some x)
    (hit : rows[i]? = some (some j)) : New.layout.labels[j]? = some x :=
  preserved atPC hit
theorem exactDomain {i : Nat} {x} (atPC : Old.layout.labels[i]? = some x) :
    (rows[i]?.join).isSome = true ↔ ∃ j : Nat, New.layout.labels[j]? = some x :=
  domain atPC
theorem histories {H : Type} {host : H → Event → H → Prop} {h k : H}
    {es : List Event} {m : Image} {j : Nat}
    (run : Execution host Required.contract Required.initial.args Old.layout 0 h es m j k) :
    ∃ y, m.labels[j]? = some y ∧ History host Required.contract (.reading Required.initial.args []) h es y k :=
  (soundness run Old.valid (start Old.valid)).2
#print axioms safe
#print axioms exactDomain
#print axioms histories
`)
	args := "oldFile,newFile,referenceFile,output"
	if pc >= 0 {
		fmt.Fprintf(&b, "theorem selected : rows[%d]? = some (some %d) := by decide +kernel\n#print axioms selected\n", pc, dst)
		args = "oldFile,newFile,referenceFile"
	}
	fmt.Fprintf(&b, "def main (args : List String) : IO UInt32 := do\n  let [%s] := args | throw <| IO.userError \"expected both services, the reference and any output table\"\n", args)
	r.checkFile(&b, "Old", "oldFile")
	next.checkFile(&b, "New", "newFile")
	required.checkFile(&b, "Required", "referenceFile")
	if pc < 0 {
		b.WriteString(`  Koto.Artifact.writeText output ((Lean.toJson rows).compress ++ "\n")
`)
	}
	b.WriteString("  return 0\n")
	return dst, b.String(), nil
}
