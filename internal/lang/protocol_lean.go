// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

func (w *Word) lean(b *strings.Builder) {
	op := w.Op
	if op == "case" {
		op = "choose"
	}
	fmt.Fprintf(b, "(.%s %d", op, w.N)
	if op == "field" || op == "payload" {
		fmt.Fprintf(b, " %d", w.M)
	}
	for _, x := range w.Args {
		b.WriteByte(' ')
		x.lean(b)
	}
	b.WriteByte(')')
}

// Slots are numbered by their introduction, including imports from peers.
func (p *Protocol) Slots() []Slot {
	out := append([]Slot(nil), p.Inputs...)
	for _, a := range p.Code {
		if a.Op == "acquire" || a.Op == "accept" {
			out = append(out, a.Slot)
		}
	}
	return out
}

// LeanSlotNames resolves loan declarations in the same order as resource IDs.
func (p *Protocol) LeanSlotNames() string {
	var names []string
	for _, slot := range p.Slots() {
		names = append(names, fmt.Sprintf("%q", slot.Name))
	}
	return "[" + strings.Join(names, ",") + "]"
}

func (p *Protocol) Resource(s Slot) Resource {
	for id, v := range p.Slots() {
		if s == v {
			return Resource{v.Kind, v.Name, id}
		}
	}
	panic("undeclared protocol slot")
}

func (p *Protocol) LeanOp(a Port) string {
	var b strings.Builder
	switch a.Op {
	case "return":
		fmt.Fprintf(&b, "(.ret %d ", a.Size)
		a.Value.lean(&b)
	case "recv", "send":
		fmt.Fprintf(&b, "(.%s %q %d ", a.Op, p.Schema(a.Type), a.Size)
		if a.Slot.Name == "" {
			b.WriteString("none")
		} else {
			fmt.Fprintf(&b, "(some %s)", LeanResource(p.Resource(a.Slot)))
		}
		if a.Op == "send" {
			b.WriteByte(' ')
			a.Value.lean(&b)
		}
	case "close":
		return ".close"
	default:
		fmt.Fprintf(&b, "(.%s %s", a.Op, LeanResource(p.Resource(a.Slot)))
	}
	b.WriteByte(')')
	return b.String()
}

func (p *Protocol) LeanInterface() string {
	var inputs, code []string
	for _, v := range p.Inputs {
		inputs = append(inputs, LeanResource(p.Resource(v)))
	}
	for _, a := range p.Code {
		code = append(code, p.LeanOp(a))
	}
	return "⟨[" + strings.Join(inputs, ",") + "],[" + strings.Join(code, ",\n") + "]⟩"
}

const PortHeader = "import Proof\nopen Koto.Port\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n"

// TargetCertificate renders a portable client directly from the checked
// interface. An image carries its original source and its normalized program.
func (p *Protocol) TargetCertificate(input []byte) string {
	var b strings.Builder
	b.WriteString(p.Certificate(nil))
	b.WriteString("def inputBytes : ByteArray := ")
	WriteSourceBytes(&b, string(input))
	b.WriteString(`
def main (args : List String) : IO Unit := do
  let [path,out] := args | throw <| IO.userError "expected input and target"
  unless (← IO.FS.readBinFile path) == inputBytes do throw <| IO.userError "input differs"
  Target.write endpoint out
`)
	return b.String()
}

// The executable reader pins both byte sequences. As for the other frontend
// fragments, name resolution and encoding the normalized term are trusted.
func (p *Protocol) Certificate(artifact []byte) string {
	var b strings.Builder
	b.WriteString(PortHeader)
	fmt.Fprintf(&b, "def endpoint : Interface := %s\n", p.LeanInterface())
	b.WriteString("theorem accepted : endpoint.valid = true := by decide\n#print axioms accepted\n")
	fmt.Fprintf(&b, "theorem host_calls (waits : Nat) : charge (List.replicate (endpoint.code.map Koto.Port.calls).sum waits) = %d * (waits+1) := direct_cost _ _\n", len(p.Code)-1)
	b.WriteString("#print axioms host_calls\n")
	b.WriteString(`theorem erased {l es d} (h : run l (start endpoint) es = some d) :
    execute (erase (start endpoint)) (attempts es) = some (erase d) := direct h
#print axioms erased
theorem budget {l es d residual} (limit : Nat) (h : run l (start endpoint) es = some d)
    (paid : meter (List.replicate (remaining (erase (start endpoint))) limit)
      ((attempts es).map Prod.fst) = some residual) :
    (attempts es).length + charge residual ≤ remaining (erase (start endpoint)) * (limit+1) ∧
    (remaining (erase (start endpoint)) * (limit+1) ≤ (attempts es).length → remaining (erase d) = 0) := by
  simpa only [direct_cost] using deadline h paid (by simp)
#print axioms budget
`)
	if artifact != nil {
		b.WriteString("def artifact : ByteArray := ")
		WriteSourceBytes(&b, string(artifact))
		b.WriteString("\ndef source : ByteArray := ")
		WriteSourceBytes(&b, p.Source)
		b.WriteString("\ndef main (args : List String) : IO Unit := do\n  let [a,s] := args | throw <| IO.userError \"expected artifact and source\"\n  unless (← IO.FS.readBinFile a) == artifact && (← IO.FS.readBinFile s) == source do\n    throw <| IO.userError \"protocol artifact or source differs\"\n")
	}
	return b.String()
}
