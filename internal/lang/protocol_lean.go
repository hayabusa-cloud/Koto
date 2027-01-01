// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

func (w *Word) lean(b *strings.Builder, names map[*Word]string) {
	if name, ok := names[w]; ok {
		b.WriteString(name)
		return
	}
	op := w.Op
	if op == "decision" {
		fmt.Fprintf(b, "rule%d", w.N)
		return
	}
	if op == "case" {
		op = "choose"
	}
	fmt.Fprintf(b, "(.%s %d", op, w.N)
	if op == "field" || op == "payload" {
		fmt.Fprintf(b, " %d", w.M)
	}
	for _, x := range w.Args {
		b.WriteByte(' ')
		x.lean(b, names)
	}
	b.WriteByte(')')
}

// Slots are numbered by their introduction, including imports from peers.
func (p *Protocol) Slots() []Slot {
	out := make([]Slot, len(p.slotIDs))
	for slot, id := range p.slotIDs {
		out[id] = slot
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
	id, ok := p.slotIDs[s]
	if !ok {
		panic("undeclared protocol slot")
	}
	return Resource{s.Kind, s.Name, id}
}

func (p *Protocol) LeanOp(a Port) string {
	return p.leanOp(a, nil)
}

func (p *Protocol) leanOp(a Port, names map[*Word]string) string {
	var b strings.Builder
	switch a.Op {
	case "return":
		fmt.Fprintf(&b, "(.ret %d ", a.Size)
		a.Value.lean(&b, names)
	case "recv", "send":
		fmt.Fprintf(&b, "(.%s %q %d ", a.Op, p.Schema(a.Type), a.Size)
		if a.Slot.Name == "" {
			b.WriteString("none")
		} else {
			fmt.Fprintf(&b, "(some %s)", LeanResource(p.Resource(a.Slot)))
		}
		if a.Op == "send" {
			b.WriteByte(' ')
			a.Value.lean(&b, names)
		}
	case "close":
		return ".close"
	default:
		fmt.Fprintf(&b, "(.%s %s", a.Op, LeanResource(p.Resource(a.Slot)))
	}
	b.WriteByte(')')
	return b.String()
}

func (p *Protocol) leanInterface(names map[*Word]string) string {
	var inputs, code []string
	for _, v := range p.Inputs {
		inputs = append(inputs, LeanResource(p.Resource(v)))
	}
	for _, a := range p.Code {
		code = append(code, p.leanOp(a, names))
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

// MachineCertificate relates the physical operands read back from Go to the
// logical expressions of the endpoint, including unused and reused cells.
func (p *Protocol) MachineCertificate(code, input []byte, recovered []*Word) string {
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
	b.WriteString(p.OperandCertificate(recovered))
	return b.String()
}

// OperandCertificate checks the expressions read back from the polling machine.
func (p *Protocol) OperandCertificate(recovered []*Word) string {
	var b strings.Builder
	b.WriteString(p.StorageCertificate())
	b.WriteString("def goValues : List (Option Word) := ")
	leanOperands(&b, recovered)
	b.WriteString(`
theorem operands : Choice.operands storage.addr [] endpoint.code goValues := by decide +kernel
#print axioms operands
theorem goRank {l es d op ops w} (h : run l (start endpoint) es = some d)
    (atOp : d.rest = op :: ops) (uses : Choice.output op = some w) :
    ∃ m value z, storage.play (storage.initial endpoint) (attempts es) = some m ∧ m.rest = d.rest ∧
      goValues[endpoint.code.length - d.rest.length]? = some (some value) ∧
      value.eval32 m.bank = some z ∧ z.toNat = w.eval d.data :=
  Choice.rank32 allocation operands h atOp uses
#print axioms goRank
`)
	if p.HasChoices() {
		b.WriteString(`theorem goMeaning {l es d op ops w} (h : run l (start endpoint) es = some d)
    (atOp : d.rest = op :: ops) (uses : Choice.output op = some w) :
    ∃ m term value z, storage.play (storage.initial endpoint) (attempts es) = some m ∧ m.rest = d.rest ∧
      terms[endpoint.code.length - d.rest.length]? = some (some term) ∧
      goValues[endpoint.code.length - d.rest.length]? = some (some value) ∧
      value.eval32 m.bank = some z ∧ term.eval d.data = some z.toNat := by
  obtain ⟨term,source,rank⟩ := meaning h atOp uses
  obtain ⟨m,value,z,played,rest,atValue,runs,eq⟩ := goRank h atOp uses
  exact ⟨m,term,value,z,played,rest,source,atValue,runs,by rw [rank,eq]⟩
#print axioms goMeaning
`)
	}
	return b.String()
}

// StorageCertificate relates the logical receives to their physical cells.
func (p *Protocol) StorageCertificate() string {
	layout := p.Storage()
	cells := make([]string, len(layout.Cells))
	for i, c := range layout.Cells {
		cells[i] = strconv.Itoa(c)
	}
	proof := fmt.Sprintf(`
def storage : Target.Layout := ⟨%d,[%s]⟩
theorem allocation : storage.valid endpoint.code = true := by decide +kernel
#print axioms allocation
theorem minimum (width : Nat) (ok : Target.Layout.room width 0 endpoint.code) :
    storage.width ≤ width := Target.Layout.optimal allocation ok
#print axioms minimum
`, layout.Width, strings.Join(cells, ","))
	if p.HasChoices() {
		proof += `theorem storedMeaning {l es d op ops w} (h : run l (start endpoint) es = some d)
    (atOp : d.rest = op :: ops) (uses : Choice.output op = some w) :
    ∃ m term, storage.play (storage.initial endpoint) (attempts es) = some m ∧ m.rest = d.rest ∧
      terms[endpoint.code.length - d.rest.length]? = some (some term) ∧
      term.eval d.data = some ((w.rename storage.addr).eval m.bank) :=
  Choice.compact accepted lowering allocation h atOp uses
#print axioms storedMeaning
`
	}
	return proof
}

func (p *Protocol) HasChoices() bool { return len(p.choices) != 0 }

// WriteLeanEndpoint defines the same endpoint for local checks, joint plans
// and replay. An unused binding still has to satisfy its decision table.
func (p *Protocol) WriteLeanEndpoint(b *strings.Builder) {
	names := make(map[*Word]string, len(p.choices))
	for i, c := range p.choices {
		name := fmt.Sprintf("decision%d", i)
		fmt.Fprintf(b, "def %s : Word := ", name)
		c.word.lean(b, names)
		fmt.Fprintf(b, "\ndef view%d : Choice.Term := ", i)
		c.view.lean(b, nil)
		table, _ := json.Marshal(c.table)
		fmt.Fprintf(b, "\ndef rows%d : List Choice.Rows := %s\n", i, table)
		fmt.Fprintf(b, "def rule%d : Choice.Term := .select view%d %d rows%d %s\n", i, i, c.size, i, name)
		fmt.Fprintf(b, "theorem %s_ok : Choice.Correct view%d.lower %s %d rows%d := Choice.sound (by decide)\n", name, i, name, c.size, i)
		fmt.Fprintf(b, "#print axioms %s_ok\n", name)
		names[c.word] = name
	}
	fmt.Fprintf(b, "def endpoint : Interface := %s\n", p.leanInterface(names))
	if !p.HasChoices() {
		return
	}
	b.WriteString("def terms : List (Option Choice.Term) := ")
	leanOperands(b, p.terms)
	b.WriteString(`
theorem lowering : Choice.aligned [] endpoint.code terms = true := by decide
#print axioms lowering
theorem meaning {l es d op ops w} (h : run l (start endpoint) es = some d)
    (atOp : d.rest = op :: ops) (uses : Choice.output op = some w) :
    ∃ term, terms[endpoint.code.length - d.rest.length]? = some (some term) ∧
      term.eval d.data = some (w.eval d.data) :=
  Choice.offered lowering h atOp uses
#print axioms meaning
`)
}

func leanOperands(b *strings.Builder, terms []*Word) {
	b.WriteByte('[')
	for i, term := range terms {
		if i != 0 {
			b.WriteByte(',')
		}
		if term == nil {
			b.WriteString("none")
		} else {
			b.WriteString("some ")
			term.lean(b, nil)
		}
	}
	b.WriteByte(']')
}

// PortSafety uses a returning execution named completion. A local check
// constructs it from fresh names. A link already has the exchange witness.
const PortSafety = `theorem endpointSafe {l es d} (path : run l (start endpoint) es = some d) :
    Progress.Safe l d := Progress.preservation accepted completion path
#print axioms endpointSafe
theorem minimumEvents {l es d} (path : run l (start endpoint) es = some d) (n : Nat) :
    (∃ more last, run l d more = some last ∧ Progress.Returned last ∧ more.length ≤ n) ↔
      Progress.work d ≤ n + 1 :=
  Progress.minimum (endpointSafe path) n
#print axioms minimumEvents
`

// Certificate checks the normalized protocol shared by all readers.
// Name resolution and encoding the normalized term are trusted.
func (p *Protocol) Certificate() string {
	var b strings.Builder
	b.WriteString(PortHeader)
	p.WriteLeanEndpoint(&b)
	b.WriteString("theorem accepted : endpoint.valid = true := by decide\n#print axioms accepted\n")
	b.WriteString(`theorem completion : Native.Frames.Completes endpoint :=
  (Progress.completes_iff accepted).mpr (by decide +kernel)
#print axioms completion
`)
	b.WriteString(PortSafety)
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
