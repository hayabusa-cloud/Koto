// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func certificate(roles []endpoint, moves []move, results []lang.Value, declarations []Role, wiring *wiringProof) string {
	var b strings.Builder
	b.WriteString("import Proof\nopen Koto Koto.Link\nnamespace Koto.LinkCertificate\nset_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	b.WriteString("def history : List Event := [")
	var events []string
	for _, m := range moves {
		if m.recipient < 0 {
			events = append(events, fmt.Sprintf(".localAction %d", m.sender))
		} else {
			events = append(events, fmt.Sprintf(".wire %d %d %s", m.sender, m.recipient, lang.LeanValue(m.value)))
		}
	}
	b.WriteString(strings.Join(events, ", ") + "]\n")
	for i, r := range roles {
		writeRole(&b, i, r, &results[i])
		fmt.Fprintf(&b, "theorem reached%d : follow %d start%d history = some end%d := by decide +kernel\n", i, i, i, i)
		fmt.Fprintf(&b, "theorem returned%d : ∃ p env, Surface.Run ⟨src%d, [], start%d.state⟩ (replies %d history) ⟨p, env, ⟨[], none⟩⟩ ∧ Surface.Returns p env %s := Link.source_return specialized%d reached%d\n", i, i, i, i, lang.LeanValue(results[i]), i, i)
		fmt.Fprintf(&b, "theorem slots%[1]d : start%[1]d.peers.length = end%[1]d.peers.length + wireUses %[1]d history := Link.follow_cost reached%[1]d\n", i)
		fmt.Fprintf(&b, "theorem target%[1]d {code : Branch.Code} (rep : Branch.Represents code 0 start%[1]d.program) : ∃ pc, Branch.MachineRun code ⟨0, start%[1]d.state⟩ (replies %[1]d history) ⟨pc, end%[1]d.state⟩ ∧ Branch.Represents code pc end%[1]d.program := (Link.follow_source reached%[1]d).machine_run rep\n", i)
		if r.Image != nil {
			fmt.Fprintf(&b, "def image%d : Branch.Code := %s\n", i, r.Program.LeanCode(r.Image))
			fmt.Fprintf(&b, "theorem imageRun%[1]d : ∃ pc, Branch.MachineRun image%[1]d ⟨0, start%[1]d.state⟩ (replies %[1]d history) ⟨pc, end%[1]d.state⟩ ∧ Branch.Represents image%[1]d pc end%[1]d.program := @target%[1]d image%[1]d (Branch.matchCode_sound (by decide))\n#print axioms imageRun%[1]d\n", i)
		}
	}
	if wiring != nil {
		writeWiringProof(&b, declarations, *wiring)
	}
	writeNetworks(&b, len(roles), true)
	b.WriteString("theorem composed : Link.Run startNetwork history endNetwork := (compose_iff ..).mpr ⟨by decide, ")
	for i := range roles {
		fmt.Fprintf(&b, "Fin.cases reached%d (", i)
	}
	b.WriteString("fun i => Fin.elim0 i" + strings.Repeat(")", len(roles)) + "⟩\n")
	b.WriteString(`theorem stopped : Stopped endNetwork := stopped_of_returns (by decide)
theorem possible (w : List Event) : (∃ u, Link.Run startNetwork w u) ↔
    w.all (Event.legal initial.size) = true ∧ ∀ i : Fin initial.size, (ports i w).IsPrefix (ports i history) :=
  prefix_iff composed stopped w
theorem maximal {w u} (run : Link.Run startNetwork w u) (done_ : Stopped u) :
    u = endNetwork ∧ ∀ i : Fin initial.size, ports i w = ports i history :=
  run.maximal_result done_ composed stopped
theorem replacement (r : Fin initial.size) (candidate : Endpoint) :
    SameBehavior startNetwork (replaceRole startNetwork r candidate) ↔
      replayPorts candidate (ports r history) = some (endNetwork r) :=
  replacement_iff composed stopped r candidate
theorem independentReplacements (next : Network initial.size) :
    SameBehavior startNetwork next ↔ ∀ i, SameBehavior startNetwork (replaceRole startNetwork i (next i)) :=
  independent_replacements_iff composed stopped
theorem separated (cap : Buffered.Capacity)
    (space : ∀ a b v, Event.wire a b v ∈ history → 0 < cap (a,b)) :
    Buffered.Run cap ⟨startNetwork, Buffered.empty⟩ (history.flatMap Buffered.split) ⟨endNetwork, Buffered.empty⟩ :=
  Buffered.of_synchronous composed space
#print axioms separated
#print axioms composed
#print axioms possible
#print axioms maximal
#print axioms replacement
#print axioms independentReplacements
end Koto.LinkCertificate
`)
	return b.String()
}

func writeRole(b *strings.Builder, i int, r endpoint, result *lang.Value) {
	var peers, names []string
	for _, id := range r.peers {
		peers = append(peers, strconv.Itoa(id))
	}
	for _, resource := range r.Program.Resources {
		names = append(names, lang.LeanName(resource.Name))
	}
	state := lang.LeanState(r.Program.Resources, r.Program.Session, r.Program.HasSession)
	indexed := r.tree.NeedsIndexedProof()
	src := fmt.Sprintf("src%d", i)
	if indexed || r.Program.HasDelimitedControl() {
		b.WriteString("set_option Elab.async false\n")
		fmt.Fprintf(b, "namespace Role%d\n", i)
		r.Program.WriteAdmittedSource(b, indexed)
		fmt.Fprintf(b, "end Role%d\ndef src%d := Role%d.source\n", i, i, i)
	} else {
		fmt.Fprintf(b, "def src%d : Surface.Program := %s\n", i, r.Program.LeanSurface())
	}
	if !indexed {
		fmt.Fprintf(b, "def residual%d : SharedReceive.Residual := %s\n", i, r.Program.LeanResidual(r.tree))
	}
	program, proof := r.tree.LeanSpecialization(indexed, src, fmt.Sprintf("residual%d", i), fmt.Sprintf("admitted%d", i))
	fmt.Fprintf(b, "def start%d : Endpoint := ⟨%s, %s, [%s]⟩\n", i, program, state, strings.Join(peers, ", "))
	r.WriteSourceCheck(b, fmt.Sprintf("witness%d", i), "["+strings.Join(names, ", ")+"]",
		fmt.Sprintf("start%d.state", i), src, fmt.Sprintf("⟨.%s, ⟨[], none⟩⟩", strings.ToLower(string(r.resultType))))
	if result != nil {
		fmt.Fprintf(b, "def end%d : Endpoint := ⟨.pure %s, ⟨[], none⟩, []⟩\n", i, lang.LeanValue(*result))
	}
	method := "by decide"
	if indexed {
		method = "by decide +kernel"
	}
	fmt.Fprintf(b, "theorem admitted%d : Surface.check src%d [%s] start%d.state = some ⟨.%s, ⟨[], none⟩⟩ := %s\n", i, i, strings.Join(names, ", "), i, strings.ToLower(string(r.resultType)), method)
	fmt.Fprintf(b, "theorem specialized%d : Surface.specialize %s [] = some start%d.program := %s\n", i, src, i, proof)
}

// PrepareCalls binds the reader of a native history to the source network
// and installed role identities. Lean reads every poll directly from the file.
func PrepareCalls(path string) (string, error) {
	report, cert, err := Prepare(path)
	if err != nil {
		return "", err
	}
	var b strings.Builder
	b.WriteString(cert)
	b.WriteString("open Koto.LinkCertificate\ndef participants : List (String × String) := [")
	for i, role := range report.Participants {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteByte('(')
		lang.WriteLeanString(&b, role.Name)
		fmt.Fprintf(&b, ", %q)", role.SourceSHA256)
	}
	b.WriteString("]\n")
	b.WriteString("theorem observed (log : Nat → CallHistory.Record) : CallHistory.check startNetwork endNetwork history log = true ↔ CallHistory.Explains startNetwork endNetwork history log := CallHistory.check_iff composed log\n#print axioms observed\n")
	b.WriteString("theorem fileAccepted (raw : Lean.Json) (count : Nat) : CallHistory.readRooms startNetwork endNetwork history participants raw = .ok count ↔ ∃ rooms, CallHistory.roomInputs initial.size participants raw = .ok rooms ∧ rooms.length = count ∧ ∀ room ∈ rooms, CallHistory.ExplainedRoom startNetwork endNetwork history participants room := CallHistory.readRooms_iff composed participants raw count\n#print axioms fileAccepted\n")
	b.WriteString("def main := CallHistory.replay startNetwork endNetwork history participants\n")
	return b.String(), nil
}

func writeNetworks(b *strings.Builder, size int, withReturns bool) {
	var starts, ends []string
	for i := range size {
		starts = append(starts, fmt.Sprintf("start%d", i))
		ends = append(ends, fmt.Sprintf("end%d", i))
	}
	fmt.Fprintf(b, "def initial : Vector Endpoint %d := #v[%s]\n", size, strings.Join(starts, ", "))
	if withReturns {
		fmt.Fprintf(b, "def finalState : Vector Endpoint %d := #v[%s]\n", size, strings.Join(ends, ", "))
	}
	fmt.Fprintf(b, "abbrev startNetwork : Network %d := fun i => initial[i]\n", size)
	if withReturns {
		fmt.Fprintf(b, "abbrev endNetwork : Network %d := fun i => finalState[i]\n", size)
	}
}

func writeWiringProof(b *strings.Builder, roles []Role, proof wiringProof) {
	ids := make(map[string]int, len(roles))
	for i, role := range roles {
		ids[role.Name] = i
	}
	var names []string
	for i, role := range roles {
		var hints, ranks []string
		for j, rank := range proof.ranks[i] {
			hint := "none"
			if peer := role.peerHint(j); peer != nil {
				hint = fmt.Sprintf("some %d", ids[*peer])
			}
			hints = append(hints, hint)
			ranks = append(ranks, strconv.Itoa(rank))
		}
		name := fmt.Sprintf("declared%d", i)
		fmt.Fprintf(b, "def %s : List Wiring.Slot := (Wiring.slots %d 0 (start%d.state.session.getD .end) [%s] start%d.peers [%s]).get (by decide)\n",
			name, i, i, strings.Join(hints, ", "), i, strings.Join(ranks, ", "))
		names = append(names, name)
	}
	fmt.Fprintf(b, "def declared := %s\n", strings.Join(names, " ++ "))
	writeMatching(b, proof)
}

func writeMatching(b *strings.Builder, proof wiringProof) {
	b.WriteString("def sends := declared.filter Wiring.Slot.sending\ndef receives := declared.filter (fun r => !r.sending)\n")
	var receiver []string
	for _, j := range proof.receiver {
		receiver = append(receiver, strconv.Itoa(j))
	}
	fmt.Fprintf(b, "def matching := sends.zip (([%s] : List Nat).filterMap (fun j => receives[j]?))\n", strings.Join(receiver, ", "))
	b.WriteString("theorem feasible : Wiring.Matching sends receives matching := by decide\n")
	b.WriteString("theorem forcedPeers {es} (m : Wiring.Matching sends receives es) : ∀ e ∈ es, Wiring.Agrees e.1 e.2 := Wiring.forced (by decide) (by decide) m\n#print axioms forcedPeers\n")
}
