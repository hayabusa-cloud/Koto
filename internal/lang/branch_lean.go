// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

// LeanResidual encodes each lexically shared continuation once.
func (p Program) LeanResidual(tree *Tree) string {
	var b strings.Builder
	var emit func(*Tree)
	emit = func(t *Tree) {
		switch t.Kind {
		case "return":
			b.WriteString("(.pure " + LeanValue(t.Value))
		case "receive":
			if t.sharedReply() {
				b.WriteString("(.shared ")
				emit(t.Next)
			} else {
				b.WriteString("(.receive ")
				emit(t.Next)
				b.WriteByte(' ')
				emit(t.No)
			}
		default:
			b.WriteString("(.seq " + p.LeanAction(t.Action) + " ")
			emit(t.Next)
		}
		b.WriteByte(')')
	}
	emit(tree)
	return b.String()
}

// LeanTree denotes the original closed program, including both receive outcomes.
func (p Program) LeanTree(tree *Tree) string {
	if tree.factored && tree.Next != nil {
		// Compact numbers every child after its parents. Name each suffix
		// once so a trace cut or relocation witness can retain a large tail.
		code := tree.Compact()
		var b strings.Builder
		b.WriteByte('(')
		for i := len(code) - 1; i >= 0; i-- {
			row := code[i]
			fmt.Fprintf(&b, "let p%d : Koto.Branch.Program := ", i)
			switch row.Kind {
			case "return":
				fmt.Fprintf(&b, ".pure %s", LeanValue(row.Value))
			case "receive":
				fmt.Fprintf(&b, ".receive p%d p%d", row.Next, row.No)
			default:
				fmt.Fprintf(&b, ".seq %s p%d", p.LeanAction(row.Action), row.Next)
			}
			b.WriteString("; ")
		}
		b.WriteString("p0)")
		return b.String()
	}
	return "(Koto.SharedReceive.expand " + p.LeanResidual(tree) + ")"
}

// LeanClosed selects the closed program checked by an indexed certificate.
func (t *Tree) LeanClosed(source string) string {
	if t.factored {
		return "ClosedContinuation.closed " + source
	}
	if t.pruned {
		return "UnusedDefinitions.closed " + source
	}
	return "GraphAdmission.closed " + source
}

// LeanSpecialization relates the chosen residual to the original typed source.
// Its surrounding certificate supplies the Koto namespace.
func (t *Tree) LeanSpecialization(indexed bool, source, residual, admitted string) string {
	if indexed {
		if t.factored {
			return "ClosedContinuation.specialized " + admitted
		}
		if t.pruned {
			return "UnusedDefinitions.specialized " + admitted
		}
		return "GraphAdmission.specialized " + admitted
	}
	if t.pruned {
		return fmt.Sprintf("UnusedDefinitions.source (p := %s) (r := %s) %s (by decide)", source, residual, admitted)
	}
	return fmt.Sprintf("SharedReceive.source (p := %s) (r := %s) (by decide)", source, residual)
}

func BranchCertificate(p Program, tree *Tree, out BranchResult, code []Instruction) string {
	var b strings.Builder
	b.WriteString("import Proof\n" + branchOpens)
	writeBranchCertificate(&b, "Koto.BranchCertificate", p, tree, out, code, branchLaws)
	return b.String()
}

const branchOpens = "open Koto.Sequence (State Result)\nopen Koto.Branch\n"

func writeBranchCertificate(b *strings.Builder, namespace string, p Program, tree *Tree, out BranchResult, code []Instruction, laws string) {
	fmt.Fprintf(b, "namespace %s\n", namespace)
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	indexed := tree.NeedsIndexedProof()
	if indexed {
		b.WriteString("set_option Elab.async false\n")
		p.WriteAdmittedSource(b)
		fmt.Fprintf(b, "def program : Program := Koto.%s\n", tree.LeanClosed("source"))
	} else {
		fmt.Fprintf(b, "def source : Koto.Surface.Program := %s\n", p.LeanSurface())
		fmt.Fprintf(b, "def residual : Koto.SharedReceive.Residual := %s\n", p.LeanResidual(tree))
		b.WriteString("def program : Program := Koto.SharedReceive.expand residual\n")
	}
	fmt.Fprintf(b, "def initial : State := %s\n", LeanState(p.Resources, p.Session, p.HasSession))
	fmt.Fprintf(b, "def expected : Result := ⟨.%s, %s⟩\n", strings.ToLower(string(out.Type)), LeanState(out.Resources, out.Session, out.HasSession))
	if indexed {
		writeIndexedTable(b, p, code)
	} else {
		fmt.Fprintf(b, "def target : Code := %s\n", p.LeanCode(code))
	}
	b.WriteString("def reserved : List String := [")
	for i, resource := range p.Resources {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString(LeanName(resource.Name))
	}
	b.WriteString("]\n")
	admission := branchAdmission
	if indexed {
		admission = indexedAdmission
	}
	fmt.Fprintf(b, admission, tree.LeanSpecialization(indexed, "source", "residual", "source_accepted"))
	b.WriteString(laws)
	fmt.Fprintf(b, "end %s\n", namespace)
}

func (p Program) LeanCode(code []Instruction) string {
	var b strings.Builder
	b.WriteByte('[')
	for i, instruction := range code {
		if i != 0 {
			b.WriteString(", ")
		}
		p.writeLeanInstruction(&b, instruction)
	}
	b.WriteByte(']')
	return b.String()
}

func (p Program) writeLeanInstruction(b *strings.Builder, i Instruction) {
	switch i.Kind {
	case "return":
		fmt.Fprintf(b, ".ret %s", LeanValue(i.Value))
	case "receive":
		fmt.Fprintf(b, ".receive %d %d", i.Next, i.No)
	default:
		fmt.Fprintf(b, ".action %s %d", p.LeanAction(i.Action), i.Next)
	}
}

const branchAdmission = `theorem source_accepted : Koto.Surface.check source reserved initial = some expected := by decide
theorem specialized : Koto.Surface.specialize source [] = some program :=
  Koto.%s
theorem accepted : check program initial = some expected :=
  Koto.Surface.checked_specializes source_accepted specialized
theorem represented : matchCode target 0 program = true :=
  (Koto.SharedReceive.matches_exact target 0 residual).symm.trans (by decide)
`

const branchLaws = `theorem refines {replies last} (run : MachineRun target ⟨0, initial⟩ replies last) :
    ∃ rest, Run ⟨program, initial⟩ replies ⟨rest, last.state⟩ ∧ Represents target last.position rest :=
  run.source_run (matchCode_sound represented)
theorem preserves {replies last} (run : MachineRun target ⟨0, initial⟩ replies last) :
    last.state.WF ∧ ∃ rest, Represents target last.position rest ∧ Typed rest last.state expected :=
  checked_machine_preserves accepted represented run
theorem returns {replies last v} (run : MachineRun target ⟨0, initial⟩ replies last)
    (returned : target[last.position]? = some (.ret v)) :
    v.type = expected.type ∧ last.state = expected.state :=
  checked_return accepted represented run returned
theorem returned_value {replies last v} (run : MachineRun target ⟨0, initial⟩ replies last)
    (returned : target[last.position]? = some (.ret v)) :
    Run ⟨program, initial⟩ replies ⟨.pure v, last.state⟩ :=
  run.return_run (matchCode_sound represented) returned
theorem source_refines {replies last} (run : MachineRun target ⟨0, initial⟩ replies last) :
    ∃ rest env tree, Koto.Surface.Run ⟨source, [], initial⟩ replies ⟨rest, env, last.state⟩ ∧
      Koto.Surface.Specializes rest env tree ∧ Represents target last.position tree :=
  Koto.Surface.machine_source_run specialized (matchCode_sound represented) run
theorem source_returns {replies last v} (run : MachineRun target ⟨0, initial⟩ replies last)
    (returned : target[last.position]? = some (.ret v)) :
    ∃ rest env, Koto.Surface.Run ⟨source, [], initial⟩ replies ⟨rest, env, last.state⟩ ∧
      Koto.Surface.Returns rest env v :=
  Koto.Surface.machine_source_return specialized (matchCode_sound represented) run returned
theorem poll_bound {replies last limit remaining}
    (run : MachineRun target ⟨0, initial⟩ replies last)
    (budget : Koto.Sequence.pollBudget limit limit (replies.map Reply.observation) = some remaining) :
    replies.length ≤ program.depth * (limit + 1) :=
  run.poll_bound (matchCode_sound represented) budget
#print axioms source_accepted
#print axioms specialized
#print axioms accepted
#print axioms represented
#print axioms refines
#print axioms preserves
#print axioms returns
#print axioms returned_value
#print axioms source_refines
#print axioms source_returns
#print axioms poll_bound
`

// ImageCertificate also binds the file supplied to an independent Lean replay.
func ImageCertificate(e Endpoint, tree *Tree, out BranchResult, code []Instruction) string {
	return imageCertificate(e, tree, out, code, "Koto.EndpointImage.replay")
}

// TargetCertificate binds the renderer to the source bytes or supplied image.
func TargetCertificate(e Endpoint, tree *Tree, out BranchResult, code []Instruction) string {
	if e.Image == nil {
		return imageCertificate(e, tree, out, code, "Koto.EndpointRender.replaySource")
	}
	return imageCertificate(e, tree, out, code, "Koto.EndpointRender.replay")
}

func imageCertificate(e Endpoint, tree *Tree, out BranchResult, code []Instruction, replay string) string {
	var b strings.Builder
	b.WriteString(ImageFacts(e, tree, out, code))
	fmt.Fprintf(&b, "def main (args : List String) : IO UInt32 := %s ", replay)
	WriteSourceBytes(&b, e.Source)
	b.WriteString(" target args\n")
	return b.String()
}

// ImageFacts proves the source and graph for readers that also check other inputs.
func ImageFacts(e Endpoint, tree *Tree, out BranchResult, code []Instruction) string {
	var b strings.Builder
	b.WriteString(BranchCertificate(e.Program, tree, out, code))
	b.WriteString("open Koto.BranchCertificate\n")
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	b.WriteString("theorem image_coverage : ∀ pc < target.length, pc ∈ Koto.EndpointImage.addresses target 0 program := ")
	if tree.NeedsIndexedProof() {
		b.WriteString("Koto.EndpointImage.covers_iff.mp covered")
	} else {
		b.WriteString("Koto.SharedReceive.coverage (p := residual) |>.mp (by decide)")
	}
	b.WriteString("\n#print axioms image_coverage\n")
	return b.String()
}

// WriteSourceBytes emits a ByteArray preserving the exact input bytes.
func WriteSourceBytes(b *strings.Builder, source string) {
	// Lean elaborates an array literal as a chain of pushes. Keep short
	// witnesses stable and bound the depth of larger ones with one string
	// literal. Each character stands for one octet, including invalid UTF-8.
	if len(source) > 1024 {
		const hex = "0123456789abcdef"
		b.WriteString(`(String.foldl (fun (b : ByteArray) c => b.push c.toUInt8) ByteArray.empty "`)
		for _, v := range []byte(source) {
			if v >= ' ' && v <= '~' && v != '"' && v != '\\' {
				b.WriteByte(v)
			} else {
				b.WriteString(`\x`)
				b.WriteByte(hex[v>>4])
				b.WriteByte(hex[v&15])
			}
		}
		b.WriteString(`")`)
		return
	}
	b.WriteString("⟨#[")
	for i, v := range []byte(source) {
		if i != 0 {
			b.WriteByte(',')
		}
		fmt.Fprint(b, v)
	}
	b.WriteString("]⟩")
}

// WriteLeanString encodes an arbitrary UTF-8 name as data in a certificate.
func WriteLeanString(b *strings.Builder, value string) {
	b.WriteString("String.fromUTF8! ")
	WriteSourceBytes(b, value)
}
