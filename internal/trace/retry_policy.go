// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
)

type retryPolicy struct {
	entry int
	rows  [][]retryEdge
}

type retryEdge struct{ cost, target int }

func readRetryPolicy(raw []byte) (*retryPolicy, error) {
	var input struct {
		Entry  *int       `json:"entry,case:strict"`
		States [][][2]int `json:"states,case:strict"`
	}
	if err := jsoninput.ReadNonNull(bytes.NewReader(raw), &input); err != nil {
		return nil, err
	}
	if input.Entry == nil {
		return nil, fmt.Errorf("missing entry")
	}
	n := len(input.States)
	if n == 0 {
		return nil, fmt.Errorf("states must contain at least one state")
	}
	if *input.Entry < 0 || *input.Entry >= n {
		return nil, fmt.Errorf("entry %d outside [0,%d)", *input.Entry, n)
	}
	p := &retryPolicy{entry: *input.Entry, rows: make([][]retryEdge, n)}
	for x, row := range input.States {
		for i, edge := range row {
			cost, dst := edge[0], edge[1]
			if cost != 0 && cost != 1 {
				return nil, fmt.Errorf("state %d edge %d requires cost 0 or 1, got %d", x, i, cost)
			}
			if dst < 0 || dst >= n {
				return nil, fmt.Errorf("state %d edge %d: target %d outside [0,%d)", x, i, dst, n)
			}
			p.rows[x] = append(p.rows[x], retryEdge{cost, dst})
		}
	}
	return p, nil
}

func (p *retryPolicy) writeCertificate(b *strings.Builder, result Result) string {
	ns := "Koto.TraceCertificate"
	if result.Fragment == "F_branch" {
		ns = "Koto.BranchTraceCertificate"
	}
	fmt.Fprintf(b, "namespace %s.Proposal\n", ns)
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	fmt.Fprintf(b, "def rows : Vector (List (Bool × Fin %d)) %d := #v[", len(p.rows), len(p.rows))
	for i, row := range p.rows {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString(list(row, func(e retryEdge) string { return fmt.Sprintf("(%t,%d)", e.cost == 1, e.target) }))
	}
	fmt.Fprintf(b, "]\ndef graph := RetryRequest.graph rows\ndef entry : Fin %d := %d\n", len(p.rows), p.entry)
	b.WriteString(`theorem per_packet : Cutover.Progress.perPacket graph = true := RetryRequest.perPacket rows
def maximum := Cutover.Progress.additional? cutEnd graph entry
theorem exact_maximum :
    match maximum with
    | some b => Cutover.Progress.CanSpend loans cutEnd graph entry b ∧
        ∀ k, Cutover.Progress.CanSpend loans cutEnd graph entry k → k ≤ b
    | none => ∀ b, ∃ k, Cutover.Progress.CanSpend loans cutEnd graph entry k ∧ b < k :=
  Cutover.Progress.additional_exact loans cutEnd entry per_packet
theorem decision : maximum.any (· ≤ retryCredit) = true ↔
    Cutover.Progress.Fits loans cutEnd (RetryPolicy.edges graph) entry cutEvents retryLimit :=
  Cutover.Progress.additional_fits inherited_credit per_packet
#print axioms exact_maximum
#print axioms decision
`)
	explanation := "none"
	if !result.SourceDone {
		if w := p.counterexample(result.Budget.RemainingCredit); w != nil {
			w.writeLean(b, len(p.rows))
			explanation = "(some counterexample)"
		}
	}
	fmt.Fprintf(b, "end %s.Proposal\nopen %s %s.Proposal\n", ns, ns, ns)
	return explanation
}
