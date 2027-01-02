// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

func LeanValue(v Value) string {
	if v.Type == Unit {
		return ".unit"
	}
	if v.Bool {
		return "(.bool true)"
	}
	return "(.bool false)"
}

// LeanResource encodes a parsed resource using its numeric identity.
func LeanResource(r Resource) string { return fmt.Sprintf("⟨.%s, %d⟩", r.Kind, r.ID) }

func writeSlotSchema(b *strings.Builder, owned string) {
	fmt.Fprintf(b, `def slots := Koto.Installed.slotsOf %[1]s
theorem schema : Koto.Installed.fits slots %[1]s := Koto.Installed.numbered rfl
#print axioms schema
`, owned)
}

// LeanAction encodes an action from a checked program.
func (p Program) LeanAction(a Action) string {
	switch a.Kind {
	case "send":
		return "(.send " + LeanValue(a.Value) + ")"
	case "recv":
		return "(.recv ." + strings.ToLower(string(a.Payload)) + ")"
	case "release":
		return "(.release " + LeanResource(p.Resources[a.Resource]) + ")"
	default:
		return ".close"
	}
}

// LeanState encodes exact source resource and session residuals.
func LeanState(resources []Resource, session []SessionAction, present bool) string {
	var b strings.Builder
	b.WriteString("⟨[")
	for i, r := range resources {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString(LeanResource(r))
	}
	b.WriteString("], ")
	if !present {
		b.WriteString("none⟩")
		return b.String()
	}
	b.WriteString("some ")
	for _, action := range session {
		direction := "recv"
		if action.Send {
			direction = "send"
		}
		fmt.Fprintf(&b, "(.%s .%s ", direction, strings.ToLower(string(action.Type)))
	}
	b.WriteString(".end")
	b.WriteString(strings.Repeat(")", len(session)))
	b.WriteString("⟩")
	return b.String()
}

// LeanProgram encodes a checked program or its unconsumed suffix.
func (p Program) LeanProgram() string {
	var b strings.Builder
	for _, a := range p.Actions {
		fmt.Fprintf(&b, "(.seq %s ", p.LeanAction(a))
	}
	fmt.Fprintf(&b, "(.pure %s)%s", LeanValue(p.Result), strings.Repeat(")", len(p.Actions)))
	return b.String()
}

// HostCertificate checks the Go printer against the actual binding and file.
// Only go/format's rendition of foreign declarations is an opaque input.
func (e Endpoint) HostCertificate(base string, role *Role, graph, direct bool, binding, file []byte) string {
	var b strings.Builder
	scope, entry := "Koto.Certificate", "main"
	code, result := "(Koto.EndpointGo.directCode Koto.Certificate.target)", "(Koto.Certificate.expected.type == .bool)"
	if role != nil {
		b.WriteString("import Proof.EndpointGo\n")
		scope, result = "Recurring", "false"
		if role.Reference() != nil {
			scope, entry = "Candidate", "Candidate.replay"
		}
		code = scope + ".code"
	} else if graph {
		scope = "Koto.BranchCertificate"
		code, result = "Koto.BranchCertificate.target", "(Koto.BranchCertificate.expected.type == .bool)"
	}
	b.WriteString(base)
	b.WriteString("\nnamespace Koto.HostCertificate\n")
	writeBytes := func(name, data string) {
		fmt.Fprintf(&b, "def %s : ByteArray := ", name)
		WriteSourceBytes(&b, data)
		b.WriteByte('\n')
	}
	writeBytes("binding", string(binding))
	decls := ""
	if e.GoHost != nil {
		decls = e.GoHost.Declarations
	}
	writeBytes("declarations", decls)
	writeBytes("file", string(file))
	fmt.Fprintf(&b, "#guard EndpointGo.accepts binding %s.reserved declarations %s %t %s file\n",
		scope, result, direct, code)
	b.WriteString("end Koto.HostCertificate\n")
	fmt.Fprintf(&b, "def %s := Koto.EndpointGo.replay %s.witness Koto.HostCertificate.binding Koto.HostCertificate.file %s\n", entry, scope, code)
	return b.String()
}

// Certificate rechecks the source result and the independently recognized
// target action order. It contains no source-controlled Lean identifiers.
func Certificate(e Endpoint, out Residual, target []Action) string {
	p := e.Program
	var b strings.Builder
	b.WriteString("import Proof\nopen Koto.Sequence\nnamespace Koto.Certificate\n")
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	b.WriteString("def program : Program := ")
	b.WriteString(p.LeanProgram() + "\n")
	fmt.Fprintf(&b, "def initial : State := %s\n", LeanState(p.Resources, p.Session, p.HasSession))
	fmt.Fprintf(&b, "def expected : Result := ⟨.%s, %s⟩\n", strings.ToLower(string(p.Result.Type)), LeanState(out.Resources, out.Session, out.HasSession))
	b.WriteString("def target : Flat := ⟨[")
	for i, action := range target {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString(p.LeanAction(action))
	}
	fmt.Fprintf(&b, "], %s⟩\n", LeanValue(p.Result))
	fmt.Fprintf(&b, "def reserved : List String := %s\n", p.leanResourceNames())
	e.WriteSourceCheck(&b, "witness", "reserved", "initial", "(Koto.FiniteText.linear program)", "expected")
	b.WriteString("theorem accepted : check program initial = some expected := by decide\n")
	b.WriteString("theorem emitted : lower program = target := by decide\n")
	b.WriteString("theorem preserves {os last} (run : MachineRun ⟨target, 0, initial⟩ os last) :\n  last.state.WF ∧ Typed last.view.program last.state expected := by\n  apply checked_machine_preserves accepted\n  simpa only [start, emitted] using run\n")
	b.WriteString(`theorem poll_bound {os last limit credit}
    (run : MachineRun ⟨target, 0, initial⟩ os last)
    (budget : pollBudget limit limit os = some credit) :
    os.length ≤ program.actions * (limit + 1) := by
  have source : MachineRun (start program initial) os last := by
    simpa only [start, emitted] using run
  simpa only [start_view] using source.poll_bound budget
#print axioms accepted
#print axioms emitted
#print axioms preserves
#print axioms poll_bound
end Koto.Certificate
`)
	return b.String()
}
