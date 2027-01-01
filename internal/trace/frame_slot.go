// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// One owner, one record at a time, no other source of returned blocks.
// Sample before each poll and once at the end, including after close.
type frameSlot struct {
	Token    uint64   `json:"token"`
	Resource string   `json:"resource"`
	Cost     uint64   `json:"blocks_per_send"`
	Blocks   []uint64 `json:"returned_blocks"`
}

type FrameReport struct {
	Resource string `json:"resource"`
	Accepted uint64 `json:"accepted"`
	Returned uint64 `json:"returned"`
	slot     *frameSlot
	resource lang.Resource
}

// The ordinary trace checker has already validated each individual event.
// Here we predict every host event from the polls and provider readings.
func (m *frameSlot) check(resources map[string]lang.Resource, loans map[Key][]lang.Resource, events []event, offers []int) (*FrameReport, error) {
	buffer, ok := resources[m.Resource]
	if !ok || buffer.Kind != "buffer" || m.Token == 0 || m.Cost == 0 {
		return nil, fmt.Errorf("expected a buffer, a nonzero token and positive blocks_per_send")
	}
	if len(m.Blocks) != len(offers)+1 {
		return nil, fmt.Errorf("expected %d returned_blocks readings, one before each poll and one at the cut", len(offers)+1)
	}
	report := &FrameReport{Resource: m.Resource, slot: m, resource: buffer}
	consume := func(kind string, generation uint64) bool {
		if len(events) == 0 || events[0].Kind != kind {
			return false
		}
		e := events[0]
		events = events[1:]
		return *e.Token == m.Token && *e.Generation == generation && (e.More == nil || !*e.More)
	}
	for i, blocks := range m.Blocks {
		n := blocks / m.Cost
		if blocks%m.Cost != 0 || n < report.Returned || n > report.Accepted {
			return nil, fmt.Errorf("reading %d: %d returned blocks cannot follow %d returns and %d accepted sends", i+1, blocks, report.Returned, report.Accepted)
		}
		if n != report.Returned {
			if !consume("cqe", n) {
				return nil, fmt.Errorf("reading %d: expected terminal for generation %d", i+1, n)
			}
			report.Returned = n
		}
		if i == len(offers) {
			break
		}
		if offers[i] == 4 || offers[i] == 5 {
			// An admission appears immediately before its successful send.
			if len(events) != 0 && events[0].Kind == "admit" {
				gen := report.Accepted + 1
				if report.Accepted != report.Returned || !consume("admit", gen) ||
					!slices.Contains(loans[Key{Token: m.Token, Generation: gen}], buffer) ||
					len(events) == 0 || events[0].Kind != "poll" || *events[0].Control != "ok" {
					return nil, fmt.Errorf("poll %d: expected one free slot and a committed send borrowing %s for generation %d", i+1, m.Resource, gen)
				}
				report.Accepted = gen
			} else if len(events) != 0 && events[0].Kind == "poll" && *events[0].Control == "ok" {
				return nil, fmt.Errorf("poll %d: committed send without admission", i+1)
			}
		}
		if len(events) == 0 || events[0].Kind != "poll" {
			return nil, fmt.Errorf("poll %d: unexpected host event", i+1)
		}
		events = events[1:]
	}
	if len(events) != 0 {
		return nil, fmt.Errorf("extra host event after the last reading")
	}
	return report, nil
}

func (r *FrameReport) writeProof(b *strings.Builder, next int) {
	m := r.slot
	blocks := list(m.Blocks, func(n uint64) string { return strconv.FormatUint(n, 10) })
	fmt.Fprintf(b, `def frameSlot : Role.Recording.FrameSlot := ⟨%d,%s,%d,%s⟩
def cursor : Role.Receipts.Cursor := ⟨%d,%t⟩
theorem recovered :
    Role.Receipts.recover frameSlot.token frameSlot.cost ⟨0,false⟩
      (Role.Receipts.calls events) frameSlot.blocks = some (cursor,events) := by decide +kernel
theorem borrowed : ∀ q ∈ finalHost.ledger.issued, frameSlot.resource ∈ loans q := by decide +kernel
theorem measured :
    finalHost.ledger.live = cursor.live frameSlot.token ∧
    cursor.accepted = Role.Receipts.accepted events ∧
    frameSlot.blocks.getLast? = some (cursor.returned * frameSlot.cost) :=
  Role.Receipts.measured (m := frameSlot) recovered settlement
#print axioms measured
theorem settled {Block : Type} {pending : List Block} {returned : Nat}
    (flow : Role.Receipts.Blocks frameSlot.cost (Role.Receipts.accepted events) returned pending)
    (sample : frameSlot.blocks.getLast? = some returned) :
    finalHost.ledger.live = [] ↔ pending = [] :=
  flow.settled (m := frameSlot) sample (by decide) recovered settlement
#print axioms settled
`, m.Token, lang.LeanResource(r.resource), m.Cost, blocks, r.Returned, r.Accepted != r.Returned)
	if next != 9+r.resource.ID {
		return
	}
	b.WriteString(`def releaseCall := BranchExecution.Event.poll (.release frameSlot.resource) ⟨⟨0,.ok⟩,false⟩
def CanRelease : Prop :=
  (Installed.next (EndpointTarget.table code) slots pc releaseCall).isSome ∧
    (Installed.observe loans finalHost releaseCall).isSome
theorem permit :
    CanRelease ↔ frameSlot.blocks.getLast? = some (Role.Receipts.accepted events * frameSlot.cost) :=
  Role.Receipts.release (m := frameSlot) (by decide) recovered settlement safe borrowed
    (by decide) next ⟨⟨0,.ok⟩,false⟩ rfl
theorem physical_release {Block : Type} {pending : List Block} {returned : Nat}
    (flow : Role.Receipts.Blocks frameSlot.cost (Role.Receipts.accepted events) returned pending)
    (sample : frameSlot.blocks.getLast? = some returned) :
    CanRelease ↔ pending = [] :=
  permit.trans (flow.empty_iff (m := frameSlot) (events := events) sample).symm
#print axioms physical_release
`)
	if r.Accepted == r.Returned {
		b.WriteString("theorem canReturn : CanRelease := permit.mpr (by decide +kernel)\n#print axioms canReturn\n")
	} else {
		b.WriteString("theorem stillBorrowed : ¬ CanRelease := mt permit.mp (by decide +kernel)\n#print axioms stillBorrowed\n")
	}
}
