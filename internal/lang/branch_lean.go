// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"slices"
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
	if tree.Next != nil && tree.NeedsIndexedProof() {
		// Compact numbers every child after its parents. Name each suffix
		// once so a trace cut or relocation witness can retain a large tail.
		code := tree.Compact()
		var b strings.Builder
		b.WriteByte('(')
		for i, row := range slices.Backward(code) {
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

// LeanSpecialization pairs the closed program with its proof of specialization
// from the admitted source. The surrounding certificate supplies the Koto namespace.
func (t *Tree) LeanSpecialization(indexed bool, source, residual, admitted string) (program, proof string) {
	if indexed {
		// Preserve shared continuations when Lean reconstructs the source.
		return "ClosedContinuation.closed " + source, "ClosedContinuation.specialized " + admitted
	}
	program = "SharedReceive.expand " + residual
	if t.pruned {
		return program, fmt.Sprintf("UnusedDefinitions.source (p := %s) (r := %s) %s (by decide)", source, residual, admitted)
	}
	return program, fmt.Sprintf("SharedReceive.source (p := %s) (r := %s) (by decide)", source, residual)
}

func BranchCertificate(e Endpoint, tree *Tree, out BranchResult, code []Instruction) string {
	var b strings.Builder
	b.WriteString("import Proof\n" + branchOpens)
	writeBranchCertificate(&b, "Koto.BranchCertificate", e, tree, out, code, true)
	return b.String()
}

const branchOpens = "open Koto.Sequence (State Result)\nopen Koto.Branch\n"

func writeBranchCertificate(b *strings.Builder, namespace string, e Endpoint, tree *Tree, out BranchResult, code []Instruction, includeLaws bool) {
	p := e.Program
	fmt.Fprintf(b, "namespace %s\n", namespace)
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	indexed := tree.NeedsIndexedProof()
	if indexed {
		b.WriteString("set_option Elab.async false\n")
	}
	p.WriteAdmittedSource(b, indexed)
	if !indexed {
		fmt.Fprintf(b, "def residual : Koto.SharedReceive.Residual := %s\n", p.LeanResidual(tree))
	}
	program, proof := tree.LeanSpecialization(indexed, "source", "residual", "source_accepted")
	fmt.Fprintf(b, "def program : Program := Koto.%s\n", program)
	fmt.Fprintf(b, "def initial : State := %s\n", LeanState(p.Resources, p.Session, p.HasSession))
	fmt.Fprintf(b, "def expected : Result := ⟨.%s, %s⟩\n", strings.ToLower(string(out.Type)), LeanState(out.Resources, out.Session, out.HasSession))
	if indexed {
		writeIndexedTable(b, p, code)
	} else {
		fmt.Fprintf(b, "def target : Code := %s\n", p.LeanCode(code))
	}
	fmt.Fprintf(b, "def reserved : List String := %s\n", p.leanResourceNames())
	e.WriteSourceCheck(b, "witness", "reserved", "initial", "source", "expected")
	admission := branchAdmission
	if indexed {
		admission = indexedAdmission
	}
	fmt.Fprintf(b, admission, proof)
	if p.HasDelimitedControl() {
		b.WriteString(`theorem frame_refines {replies last} (run : MachineRun target ⟨0, initial⟩ replies last) :
    ∃ start rest env tree, Koto.Delimited.fromFrames inputs control = some start ∧
      Koto.Surface.Run ⟨start, [], initial⟩ replies ⟨rest, env, last.state⟩ ∧
      Koto.Surface.Specializes rest env tree ∧ Represents target last.position tree :=
  Koto.Delimited.machine_frames frame_source specialized (matchCode_sound represented) run
#print axioms frame_refines
`)
	}
	if includeLaws {
		writeSlotSchema(b, "initial.owned")
		b.WriteString(branchLaws)
		writeLayoutFacts(b, indexed, code)
	}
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
theorem source_result_iff {replies after v} :
    (∃ rest env, Koto.Surface.Run ⟨source, [], initial⟩ replies ⟨rest, env, after⟩ ∧
      Koto.Surface.Returns rest env v) ↔
    ∃ pc, machineExecute target ⟨0, initial⟩ replies = some ⟨pc, after⟩ ∧
      target[pc]? = some (.ret v) :=
  Koto.Surface.return_iff specialized (matchCode_sound represented)
theorem source_cut : Koto.Surface.Cut slots expected ⟨source, [], initial⟩ {} ⟨target, 0⟩ :=
  Koto.Surface.entry source_accepted specialized represented schema
theorem source_exact {events loans snapshot} (plan : Koto.LiveRevision.Plan target events) :
    (∃ rest ledger, Koto.Surface.History loans ⟨source, [], initial⟩ {} events rest ledger ∧
      Koto.Surface.owner rest ledger = snapshot) ↔
    (plan.play slots 0).isSome ∧
      Koto.Installed.replay loans ⟨initial.owned, {}⟩ events = some snapshot :=
  source_cut.exact plan
theorem schedule_exact : Koto.Kernel.ScheduleExact source initial expected program target :=
  Koto.Kernel.schedule_exact source_accepted specialized represented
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
#print axioms source_result_iff
#print axioms source_cut
#print axioms source_exact
#print axioms schedule_exact
#print axioms poll_bound
`

// ImageCertificate also binds the file supplied to an independent Lean replay.
func ImageCertificate(e Endpoint, tree *Tree, out BranchResult, code []Instruction) string {
	return imageCertificate(e, tree, out, code, false)
}

// TargetCertificate binds the renderer to the source bytes or supplied image.
func TargetCertificate(e Endpoint, tree *Tree, out BranchResult, code []Instruction) string {
	return imageCertificate(e, tree, out, code, true)
}

func imageCertificate(e Endpoint, tree *Tree, out BranchResult, code []Instruction, render bool) string {
	var b strings.Builder
	b.WriteString(BranchCertificate(e, tree, out, code))
	replay := "Koto.EndpointImage.replay"
	if render {
		b.WriteString(driverLaws)
		replay = "Koto.EndpointRender.replay"
		if e.Image == nil {
			replay = "Koto.EndpointRender.replaySource"
		}
		replay = "Koto.EndpointReceipt.replay Koto.BranchCertificate.witness Koto.BranchCertificate.target " + replay
	} else {
		replay += " Koto.BranchCertificate.witness Koto.BranchCertificate.target"
	}
	fmt.Fprintf(&b, "def main (args : List String) : IO UInt32 := %s args\n", replay)
	return b.String()
}

const driverLaws = `namespace Koto.BranchCertificate
theorem driver_returns {ext bytes replies v k}
    (made : EndpointRender.render ext target = .ok bytes)
    (observed : EndpointDriver.observe ext target.length bytes replies = some (EndpointTarget.valueTag v,k)) :
    k = (replies.map (EndpointDriver.charge (EndpointDriver.storage ext))).sum +
        ((EndpointDriver.storage ext).header.length + 1) ∧
    v.type = expected.type ∧ ∃ rest env,
      Surface.Run ⟨source,[],initial⟩ replies ⟨rest,env,expected.state⟩ ∧ Surface.Returns rest env v :=
  EndpointDriver.surface_return made specialized accepted represented observed
theorem driver_admission {ext bytes} (made : EndpointRender.render ext target = .ok bytes)
    (loans : Lifetime.Loans) (events : List BranchExecution.Event) :
    ((EndpointHost.execute ext target.length bytes slots 0 events).isSome ∧
      (Installed.replay loans ⟨initial.owned,{}⟩ events).isSome) ↔
    (BranchExecution.execute loans (Installed.start program initial) events).isSome :=
  EndpointHost.admission (state := Installed.start program initial) (out := expected)
    made ⟨accepted,schema,matchCode_sound represented⟩ loans events
#print axioms driver_returns
#print axioms driver_admission
end Koto.BranchCertificate
`

// Source and image certificates use the same address contract. A graph
// with distinct instructions is minimal for the given source. The stronger
// behavioral minimum also permits a different source to ignore a reply.
func writeLayoutFacts(b *strings.Builder, indexed bool, code []Instruction) {
	b.WriteString("theorem image_coverage : ∀ pc < target.length, pc ∈ Koto.EndpointImage.addresses target 0 program := ")
	if indexed {
		b.WriteString("Koto.EndpointImage.covers_iff.mp covered")
	} else {
		b.WriteString("Koto.SharedReceive.coverage (p := residual) |>.mp (by decide)")
	}
	b.WriteString(`
theorem image_positions {other : Code} (rep : Represents other 0 program)
    (covered : Koto.EndpointImage.covers other program = true) :
    (∀ w, Koto.BehavioralRelocation.follow other 0 w =
      Koto.BehavioralRelocation.follow target 0 w) ↔ other = target :=
  Koto.LayoutMap.positions_iff rep (matchCode_sound represented) covered
    (Koto.EndpointImage.covers_iff.mpr image_coverage)
#print axioms image_coverage
#print axioms image_positions
`)
	var distinct string
	if DistinctRows(code) {
		b.WriteString(`theorem image_distinct : (target.map Koto.SharedReceive.discardEqual).Nodup :=
  Koto.GraphMinimum.distinct_sound (by decide +kernel)
theorem image_minimum {other : Code} {entry : Nat} {q : Program} (rep : Represents other entry q)
    (same : ∀ bits, Koto.EndpointBehavior.observe program bits = Koto.EndpointBehavior.observe q bits) :
    target.length ≤ other.length :=
  Koto.GraphMinimum.minimum (matchCode_sound represented) image_coverage image_distinct rep same
theorem image_round_trip {other : Code} {q : Program} {pc dst : Nat} (rep : Represents other 0 q)
    (move : (Koto.BehavioralRelocation.table target other program q)[pc]? = some (some dst)) :
    (Koto.BehavioralRelocation.table other target q program)[dst]? = some (some pc) :=
  Koto.GraphMinimum.round_trip (matchCode_sound represented) rep image_distinct move
#print axioms image_minimum
#print axioms image_round_trip
`)
		distinct = "List.Pairwise.imp (fun ne eq => ne (congrArg _ eq)) (List.pairwise_map.mp image_distinct)"
	} else if DistinctInstructions(code) {
		distinct = "Koto.GraphMinimum.distinct_sound (by decide +kernel)"
	} else {
		return
	}
	fmt.Fprintf(b, `theorem image_quotient : Koto.LayoutMap.Quotient target program :=
  Koto.LayoutMap.quotient (matchCode_sound represented) (Koto.EndpointImage.covers_iff.mpr image_coverage)
    (%s)
#print axioms image_quotient
`, distinct)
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
