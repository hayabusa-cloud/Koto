// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func writeTurns(b *strings.Builder, name string, turns []fifoTurn) {
	fmt.Fprintf(b, "def %s : List Turn := [", name)
	for i, e := range turns {
		if i > 0 {
			b.WriteString(", ")
		}
		switch e.operation {
		case "send":
			fmt.Fprintf(b, ".send %d %d %s", e.actor, e.peer, lang.LeanValue(e.value))
		case "receive":
			fmt.Fprintf(b, ".recv %d %d %s", e.peer, e.actor, lang.LeanValue(e.value))
		default:
			fmt.Fprintf(b, ".localAction %d", e.actor)
		}
	}
	b.WriteString("]\n")
}

func fifoCertificate(net network, width int, best, blocked fifoRun, recurring []*lang.Role) string {
	var b strings.Builder
	b.WriteString("import Proof\nopen Koto Koto.Link Koto.Link.Buffered\nnamespace Koto.FIFOCertificate\nset_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	writeTurns(&b, "history", best.turns)
	if recurring != nil {
		writeRecurringNetwork(&b, net, recurring)
	} else {
		for i, r := range net.endpoints {
			writeRole(&b, i, r, &best.returns[i])
			fmt.Fprintf(&b, "def row%[1]d := localWord %[1]d history\ntheorem reached%[1]d : replayPorts start%[1]d row%[1]d = some end%[1]d := by decide\n", i)
			fmt.Fprintf(&b, "theorem returned%[1]d : ∃ p env, Surface.Run ⟨src%[1]d, [], start%[1]d.state⟩ (row%[1]d.map Port.reply) ⟨p, env, ⟨[], none⟩⟩ ∧ Surface.Returns p env %[2]s := Buffered.source_return specialized%[1]d reached%[1]d\n", i, lang.LeanValue(best.returns[i]))
			fmt.Fprintf(&b, "theorem target%[1]d {code : Branch.Code} (rep : Branch.Represents code 0 start%[1]d.program) : ∃ pc, Branch.MachineRun code ⟨0, start%[1]d.state⟩ (row%[1]d.map Port.reply) ⟨pc, end%[1]d.state⟩ ∧ Branch.Represents code pc end%[1]d.program := (Buffered.source_run reached%[1]d).machine_run rep\n", i)
			if r.Image != nil {
				fmt.Fprintf(&b, "def image%d : Branch.Code := %s\n", i, r.Program.LeanCode(r.Image))
				fmt.Fprintf(&b, "theorem imageRun%[1]d : ∃ pc, Branch.MachineRun image%[1]d ⟨0, start%[1]d.state⟩ (row%[1]d.map Port.reply) ⟨pc, end%[1]d.state⟩ ∧ Branch.Represents image%[1]d pc end%[1]d.program := @target%[1]d image%[1]d (Branch.matchCode_sound (by decide))\n#print axioms imageRun%[1]d\n", i)
			}
		}
		if net.wiring != nil {
			writeWiringProof(&b, net.roles, *net.wiring)
		}
		writeNetworks(&b, len(net.roles), true)
	}
	fmt.Fprintf(&b, "def minimum : Nat := %d\n", width)
	b.WriteString(`abbrev capacity : Capacity := fun _ => minimum
def start : Room initial.size := ⟨startNetwork, empty⟩
def finish : Room initial.size := ⟨endNetwork, empty⟩
theorem composed : Buffered.Run capacity start history finish :=
  checked_complete (by decide) (by decide) (by decide)
theorem returned : ∀ i, (finish.roles i).returned = true := by decide
theorem stopped : Buffered.Stopped capacity finish := Buffered.stopped_of_returns returned
theorem possible (w : List Turn) : (∃ u, Buffered.Run capacity start w u) ↔
    w.all (Turn.legal initial.size) = true ∧ (drain capacity empty w).isSome = true ∧
      ∀ i : Fin initial.size, (localWord i w).IsPrefix (localWord i history) :=
  Buffered.prefix_iff composed stopped w
theorem reachableCut (x : Positions) :
    (∃ w u, Buffered.Run capacity start w u ∧ ∀ i, localWord i w = (localWord i history).take (x i)) ↔
      CutFits capacity empty history x :=
  cut_iff composed (fun _ => Nat.zero_le _) x
theorem checkCut (x : Positions) : accepts capacity start (slice x history) = true ↔
    CutFits capacity empty history x :=
  cut_check composed (fun _ => Nat.zero_le _) x
theorem change (next : Capacity) (candidate : Room initial.size) :
    Fits next candidate.queues ∧ Buffered.SameBehavior capacity next start candidate ↔
      start.queues = candidate.queues ∧
      (∀ i : Fin initial.size, replayPorts (candidate.roles i) (localWord i history) = some (finish.roles i)) ∧
      ∀ r, (∀ u, Reachable capacity start u → (u.queues r).length ≤ next r) ∧
        (UnderPressure capacity start r → next r ≤ capacity r) :=
  transfer_iff composed returned (fun _ => Nat.zero_le _)
theorem completes : CanReturn capacity start := ⟨history, finish, composed, returned, rfl⟩
`)
	if width > 0 {
		writeTurns(&b, "blockedHistory", blocked.turns)
		b.WriteString(`abbrev smaller : Capacity := fun _ => minimum - 1
def stall := after smaller start blockedHistory
theorem reachedStall : Buffered.Run smaller start blockedHistory stall := checked_run (by decide)
theorem tooSmall : ¬ CanReturn smaller start :=
  deadlock_excludes_return reachedStall (stopped_of_no_turn (by decide)) (by decide)
theorem least (b : Nat) : CanReturn (fun _ => b) start ↔ minimum ≤ b :=
  minimum_uniform completes (fun _ => tooSmall) b
#print axioms tooSmall
`)
	} else {
		b.WriteString("theorem least (b : Nat) : CanReturn (fun _ => b) start ↔ minimum ≤ b := minimum_uniform completes (fun h => (Nat.not_lt_zero _ h).elim) b\n")
	}
	if recurring != nil {
		b.WriteString(`theorem rounds (b k : Nat) :
    (∃ h, Role.FIFO.Executes (fun _ => b) team (k+1) h) ↔ minimum ≤ b :=
  (Role.FIFO.horizon_iff checkedTeam k).trans (least b)
#print axioms rounds
`)
		writeRepeatedPlan(&b, "capacity", "")
	}
	b.WriteString("#print axioms composed\n#print axioms least\n#print axioms possible\n#print axioms reachableCut\n#print axioms checkCut\n#print axioms change\nend Koto.FIFOCertificate\n")
	return b.String()
}
