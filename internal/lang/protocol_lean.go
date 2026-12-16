// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strconv"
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
	b.WriteString(p.Certificate())
	b.WriteString(p.StorageCertificate())
	b.WriteString("def inputBytes : ByteArray := ")
	WriteSourceBytes(&b, string(input))
	b.WriteString(`
def main (args : List String) : IO Unit := do
  let [path,out] := args | throw <| IO.userError "expected input and target"
  unless (← IO.FS.readBinFile path) == inputBytes do throw <| IO.userError "input differs"
  Target.write endpoint storage out
`)
	return b.String()
}

// ImageCertificate checks a portable image on its own. A caller with the
// original source can additionally check it against the embedded bytes.
func (p *Protocol) ImageCertificate(image []byte) string {
	var b strings.Builder
	b.WriteString(p.Certificate())
	b.WriteString("def image : ByteArray := ")
	WriteSourceBytes(&b, string(image))
	b.WriteString("\ndef source : ByteArray := ")
	WriteSourceBytes(&b, p.Source)
	b.WriteString(`
def main (args : List String) : IO Unit := do
  let path :: rest := args | throw <| IO.userError "expected protocol image"
  unless (← IO.FS.readBinFile path) == image do throw <| IO.userError "protocol image differs"
  match rest with
  | [] => pure ()
  | [s] => unless (← IO.FS.readBinFile s) == source do throw <| IO.userError "protocol source differs"
  | _ => throw <| IO.userError "expected protocol image and optional source"
`)
	return b.String()
}

// MachineCertificate binds the Go artifact to the exact compilation input,
// which can itself be an image. Check the physical slots independently.
func (p *Protocol) MachineCertificate(code, input []byte) string {
	var b strings.Builder
	b.WriteString(p.Certificate())
	b.WriteString("def artifact : ByteArray := ")
	WriteSourceBytes(&b, string(code))
	b.WriteString("\ndef source : ByteArray := ")
	WriteSourceBytes(&b, string(input))
	b.WriteString(`
def main (args : List String) : IO Unit := do
  let [a,s] := args | throw <| IO.userError "expected artifact and source"
  unless (← IO.FS.readBinFile a) == artifact && (← IO.FS.readBinFile s) == source do
    throw <| IO.userError "protocol artifact or source differs"
`)
	b.WriteString(p.StorageCertificate())
	return b.String()
}

// StorageCertificate relates the logical receives to their physical cells.
func (p *Protocol) StorageCertificate() string {
	layout := p.Storage()
	cells := make([]string, len(layout.Cells))
	for i, c := range layout.Cells {
		cells[i] = strconv.Itoa(c)
	}
	return fmt.Sprintf(`
def storage : Target.Layout := ⟨%d,[%s]⟩
theorem allocation : storage.valid endpoint.code = true := by decide +kernel
#print axioms allocation
theorem minimum (width : Nat) (ok : Target.Layout.room width 0 endpoint.code) :
    storage.width ≤ width := Target.Layout.optimal allocation ok
#print axioms minimum
`, layout.Width, strings.Join(cells, ","))
}

// Certificate checks the normalized protocol shared by all readers.
// Name resolution and encoding the normalized term are trusted.
func (p *Protocol) Certificate() string {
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
	return b.String()
}
