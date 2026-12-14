// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/trace"
)

// The paired plan is already in dependency order. A new call follows
// its role's previous call and, for a delivery, the adjacent producer.
// Round zero is the reported past. A blocked call has no round.
func (c *PortCut) planRounds(b *strings.Builder, roles []portRole, ids map[string]int, steps []PortStep) {
	const blocked = -1
	held := make(map[int]*Holding, len(c.Held))
	for i := range c.Held {
		held[c.Held[i].Ticket] = &c.Held[i]
	}
	last := make([]int, len(roles))
	at := make([][]int, len(roles))
	height := 0
	for _, step := range steps {
		i := ids[step.Role]
		local := c.Roles[step.Role]
		if step.Position < local.Position || last[i] == blocked {
			continue
		}
		if step.Position >= local.LoanLimit {
			last[i] = blocked
			continue
		}
		after := last[i]
		action := roles[i].Code[step.Position]
		switch action.Op {
		case "delegate", "release":
			// The same ticket can visit several slots. Only the current
			// holder can lend this slot at the reported cut.
			if h := held[step.Token]; h != nil && h.Role == step.Role && h.Slot == action.Slot.Name {
				h.RelinquishRound = after + 1
			}
		case "recv", "accept":
			sent := last[ids[step.Peer]]
			if sent == blocked {
				last[i] = blocked
				continue
			}
			after = max(after, sent)
		}
		last[i] = after + 1
		at[i] = append(at[i], last[i])
		height = max(height, last[i])
	}

	// Transpose in manifest order, independent of the rendezvous order.
	c.Rounds = make([][]string, height)
	c.LoanLimits = []LoanLimit{}
	windows := make([]string, len(roles))
	lanes := make([][]int, height)
	for i, r := range roles {
		name := r.Role.Name
		local := c.Roles[name]
		for _, round := range at[i] {
			c.Rounds[round-1] = append(c.Rounds[round-1], name)
			lanes[round-1] = append(lanes[round-1], i)
		}
		if len(local.BlockedBy) != 0 {
			c.LoanLimits = append(c.LoanLimits, LoanLimit{Occurrence{name, local.LoanLimit}, local.BlockedBy})
		}
		windows[i] = fmt.Sprintf("(%d,%s)", local.LoanLimit, leanLoanKeys(local.BlockedBy))
	}
	batches := make([]string, height)
	for i, batch := range lanes {
		batches[i] = natList(batch)
	}
	fmt.Fprintf(b, "theorem limits : Cut.windows plan messages tickets rows = [%s] := by decide\n#print axioms limits\n", strings.Join(windows, ","))
	fmt.Fprintf(b, "def rounds : List (List Nat) := [%s]\n", strings.Join(batches, ","))
	relinquish := make([]int, len(c.Held))
	for i, h := range c.Held {
		relinquish[i] = h.RelinquishRound
	}
	fmt.Fprintf(b, "def relinquishRounds : List Nat := %s\n", natList(relinquish))
	b.WriteString(roundsProof)
}

func leanLoanKeys(qs []trace.Key) string {
	keys := make([]string, len(qs))
	for i, q := range qs {
		keys[i] = fmt.Sprintf("⟨%d,%d⟩", q.Token, q.Generation)
	}
	return "[" + strings.Join(keys, ",") + "]"
}

const roundsProof = `open Koto.Lifetime.Causal
def reported := Cut.counts (Cut.positions rows)
def ceilings := Cut.limitsFor plan messages tickets rows
theorem checkedRounds : Cut.checkRounds (Cut.graph plan) ceilings reported rounds := by
  unfold ceilings reported Cut.limitsFor
  rw [limits, recorded]
  decide
#print axioms checkedRounds
theorem attained : Cut.Rounds (Cut.graph plan) ceilings rounds.length reported
    (Cut.finish reported rounds) := (Cut.optimal checkedRounds).1
#print axioms attained
theorem earliest {n z} (h : Cut.Rounds (Cut.graph plan) ceilings n reported z) :
    Below z (Cut.finish reported (rounds.take n)) ∧ Below z (Cut.finish reported rounds) ∧
    (z = Cut.finish reported rounds → rounds.length ≤ n) :=
  (Cut.optimal checkedRounds).2.2 n z h
#print axioms earliest
def relinquishes (h : Holding) (d : Nat) : Bool :=
  let (i,r) := h.site
  let k := ((rounds.take d).filter fun batch => i ∈ batch).length
  rows[i]?.any fun row =>
    let ops := row.service.final.rest.take k
    ops.contains (.delegate r) || ops.contains (.release r)
theorem relinquishments : held.length = relinquishRounds.length ∧
    (held.zip relinquishRounds).all (fun (h,d) =>
      if d = 0 then !relinquishes h rounds.length
      else relinquishes h d && !relinquishes h (d-1)) := by decide
#print axioms relinquishments
`
