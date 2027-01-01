// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func writeSamples(b *strings.Builder, net network, roles []*lang.Role, logs []Recording) {
	b.WriteString("import Proof.RoleComposition\nimport Proof.RoleReceipts\nimport Proof.RoleContract\nimport Proof.RoleMinimum\nopen Koto Koto.Link Koto.Link.Buffered\nset_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n")
	writeRecurringMembers(b, net, roles)
	var files strings.Builder
	ids := make(map[string]int, len(net.roles))
	for i, role := range net.roles {
		ids[role.Name] = i
	}
	for i, log := range logs {
		b.WriteString(log.Execution.Certificate)
		ep := net.endpoints[i]
		var bits, messages []string
		for j, bit := range log.Execution.Committed {
			at := j % len(ep.peers)
			bits = append(bits, fmt.Sprintf("⟨%t,%d,%t⟩", ep.Session[at].Send, ep.peers[at], bit))
		}
		offset := 0
		for j, action := range roles[i].Word() {
			hint := "none"
			if name := net.roles[i].peerHint(j); name != nil {
				hint = fmt.Sprintf("some %d", ids[*name])
			}
			rank := 0
			if net.wiring != nil {
				rank = net.wiring.ranks[i][j]
			}
			width := roles[i].MessageWidth(j)
			messages = append(messages, fmt.Sprintf("(⟨%d,%d,%t,%s,%s,%d,%d⟩,%d)",
				i, j, action.Send, lang.LeanName(string(action.Type)), hint, ep.peers[offset], rank, width))
			offset += width
		}
		fmt.Fprintf(b, `namespace Koto.Record%[1]d
def sample : Role.Cut.Sample :=
  ⟨player%[1]d,Member%[1]d.slots,loans,events,pc,finalHost,[%[2]s],
    Member%[1]d.checked,rfl,Member%[1]d.schema,dispatch,settlement,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
end Koto.Record%[1]d
`, i, strings.Join(bits, ","))
		if i > 0 {
			files.WriteString(",\n")
		}
		// The manifest permits arbitrary Unicode names as trace keys.
		fmt.Fprintf(&files, "Record%d.inputFile (", i)
		lang.WriteLeanString(&files, log.Name)
		fmt.Fprintf(&files, ") [%s] Record%d.sample", strings.Join(messages, ","), i)
	}
	fmt.Fprintf(b, `def files : Vector Role.Cut.Input %d := #v[%s]
theorem routesAgree : Role.Cut.wired files = true := by decide +kernel
#print axioms routesAgree
abbrev logs (i : Fin files.size) := files[i].sample
abbrev recorded := Role.Cut.words logs
theorem localReplay (i : Fin files.size) :
    Role.Cut.Reaches (logs i) ((logs i).bits.map Role.Cut.Bit.port) :=
  (logs i).reaches
#print axioms localReplay
open Role in
theorem workers (i : Fin files.size) (script : List Live.Command)
    (same : Live.polls script = Role.Execution.polls (logs i).events) :
    let s := logs i
    (∃ last, Live.drive (s.member.code,0) script = some (Role.Execution.offers s.events,last)) ∧
      Installed.replay s.loans (Role.Execution.initial s.member.spec) s.events = some s.host := by
  let s := logs i
  have entry := (Role.Execution.start (loans := s.loans) s.checked s.schema).1
  exact ((Role.Execution.replacement s.checked entry script same).mp
    ⟨⟨s.pc,s.driver⟩,s.owner⟩).2
#print axioms workers
`, len(logs), files.String())
	if net.wiring != nil {
		b.WriteString("def declared := files.toList.flatMap fun x => x.messages.map Prod.fst\n")
		writeMatching(b, *net.wiring)
	}
}

func writeReplay(b *strings.Builder, manifest, index []byte) {
	b.WriteString("def main := Role.Cut.replay ")
	lang.WriteSourceBytes(b, string(manifest))
	b.WriteByte(' ')
	lang.WriteSourceBytes(b, string(index))
	b.WriteString(" files.toList\n")
}

func writeRendezvous(b *strings.Builder, moves []move, consistent bool) {
	var events []string
	for _, m := range moves {
		events = append(events, fmt.Sprintf(".wire %d %d %s", m.sender, m.recipient, lang.LeanValue(m.value)))
	}
	fmt.Fprintf(b, `def order : List Link.Event := [%s]
theorem maximal : Role.Cut.maximal recorded order = true := by decide +kernel
`, strings.Join(events, ","))
	if !consistent {
		b.WriteString(`theorem refused : ¬ Role.Cut.Rendezvous recorded := by
  rw [Role.Cut.rendezvous_iff maximal]
  decide +kernel
#print axioms refused
`)
		return
	}
	b.WriteString(`theorem simultaneous : Role.Cut.Rendezvous recorded :=
  (Role.Cut.rendezvous_iff maximal).mpr (by decide +kernel)
theorem joint : ∃ w : List Link.Event, w.all (Link.Event.legal files.size) = true ∧
    ∀ i : Fin files.size, ports i w = (logs i).bits.map Role.Cut.Bit.port ∧
      Role.Cut.Reaches (logs i) (ports i w) :=
  Role.Cut.joint_rendezvous simultaneous
#print axioms joint
`)
}

func writeImpossible(b *strings.Builder, run recordedRun) {
	writeTurns(b, "order", run.turns)
	fmt.Fprintf(b, `theorem maximal : Role.Cut.stalled recorded %d order = true := by decide +kernel
theorem refused (b : Nat) : ¬ Role.Cut.Buffered recorded b :=
  Role.Cut.impossible maximal (by decide +kernel) (by decide +kernel) b
#print axioms refused
`, run.width)
}

func writeBuffered(b *strings.Builder, run, smaller recordedRun) {
	writeTurns(b, "order", run.turns)
	fmt.Fprintf(b, `def width : Nat := %d
theorem maximal : Role.Cut.stalled recorded width order = true := by decide +kernel
theorem simultaneous : Role.Cut.Buffered recorded width :=
  (Role.Cut.buffered_iff maximal).mpr (by decide +kernel)
`, run.width)
	if run.width > 0 {
		writeTurns(b, "blocked", smaller.turns)
		b.WriteString(`theorem insufficient : Role.Cut.stalled recorded (width-1) blocked = true := by decide +kernel
theorem lower : 0 < width → ¬ Role.Cut.Buffered recorded (width-1) := by
  intro _
  rw [Role.Cut.buffered_iff insufficient]
  decide +kernel
`)
	} else {
		b.WriteString("theorem lower : 0 < width → ¬ Role.Cut.Buffered recorded (width-1) := fun h => (Nat.lt_irrefl 0 h).elim\n")
	}
	b.WriteString(`theorem least (b : Nat) : Role.Cut.Buffered recorded b ↔ width ≤ b :=
  Role.Cut.minimum simultaneous lower b
#print axioms least
def pending : Route → List Sequence.Value
`)
}

func writeQueue(b *strings.Builder, edge route, q []lang.Value) {
	bits := make([]string, len(q))
	for i, v := range q {
		bits[i] = lang.LeanValue(v)
	}
	fmt.Fprintf(b, "  | (%d,%d) => [%s]\n", edge[0], edge[1], strings.Join(bits, ","))
}

func finishBuffered(b *strings.Builder) {
	b.WriteString(`  | _ => []
theorem remaining : ∀ a b : Fin files.size,
    Role.Cut.outstanding recorded a b = pending (a,b) := by decide +kernel
theorem joint : ∃ w q, Role.FIFO.Trace (fun _ => width) (fun i => (logs i).member)
    empty (fun _ => 0) w ∧ drain (fun _ => width) empty w = some q ∧
    (∀ i : Fin files.size, localWord i w = (logs i).bits.map Role.Cut.Bit.port ∧
      Role.Cut.Reaches (logs i) (localWord i w)) ∧
    ∀ a b : Fin files.size, q (a,b) = pending (a,b) := by
  obtain ⟨w,q,trace,wire,rows,queued⟩ := Role.Cut.joint_fifo simultaneous
  exact ⟨w,q,trace,wire,rows,fun a b => (queued a b).trans (remaining a b)⟩
#print axioms joint
`)
}
