// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

type retryPolicy struct {
	entry int
	rows  [][]retryEdge
}

type retryEdge struct{ cost, target int }

func readRetryPolicy(raw []byte) (*retryPolicy, error) {
	d := json.NewDecoder(bytes.NewReader(raw))
	if tok, err := d.Token(); err != nil || tok != json.Delim('{') {
		return nil, fmt.Errorf("expected an object with entry and states")
	}
	var entry *int
	var rows [][][]*int
	for d.More() {
		name, err := d.Token()
		if err != nil {
			return nil, err
		}
		switch name {
		case "entry":
			if entry != nil || d.Decode(&entry) != nil || entry == nil {
				return nil, fmt.Errorf("expected one integer entry")
			}
		case "states":
			if rows != nil || d.Decode(&rows) != nil || rows == nil {
				return nil, fmt.Errorf("expected one states array containing arrays of integer pairs")
			}
		default:
			return nil, fmt.Errorf("unknown field %q", name)
		}
	}
	if _, err := d.Token(); err != nil {
		return nil, err
	}
	if _, err := d.Token(); err != io.EOF {
		return nil, fmt.Errorf("expected one retry policy object")
	}
	if entry == nil || *entry < 0 || *entry >= len(rows) {
		return nil, fmt.Errorf("expected states and an entry indexing that array")
	}
	p := &retryPolicy{entry: *entry, rows: make([][]retryEdge, len(rows))}
	for x, row := range rows {
		if row == nil {
			return nil, fmt.Errorf("state %d requires an array of edges", x)
		}
		for i, edge := range row {
			if len(edge) != 2 || edge[0] == nil || edge[1] == nil {
				return nil, fmt.Errorf("state %d edge %d requires [cost, target]", x, i)
			}
			cost, dst := *edge[0], *edge[1]
			if (cost != 0 && cost != 1) || dst < 0 || dst >= len(rows) {
				return nil, fmt.Errorf("state %d edge %d requires cost 0 or 1 and a target in [0,%d)", x, i, len(rows))
			}
			p.rows[x] = append(p.rows[x], retryEdge{cost, dst})
		}
	}
	return p, nil
}

func (p *retryPolicy) certificate(endpoint lang.Endpoint, result Result) string {
	ns := "Koto.TraceCertificate"
	if result.Fragment == "F_branch" {
		ns = "Koto.BranchTraceCertificate"
	}
	var b strings.Builder
	fmt.Fprintf(&b, "namespace %s.Proposal\n", ns)
	b.WriteString("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
	fmt.Fprintf(&b, "def rows : Vector (List (Bool × Fin %d)) %d := #v[", len(p.rows), len(p.rows))
	for i, row := range p.rows {
		if i != 0 {
			b.WriteString(", ")
		}
		b.WriteString(list(row, func(e retryEdge) string { return fmt.Sprintf("(%t,%d)", e.cost == 1, e.target) }))
	}
	fmt.Fprintf(&b, "]\ndef graph := RetryRequest.graph rows\ndef entry : Fin %d := %d\n", len(p.rows), p.entry)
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
			w.writeLean(&b, len(p.rows))
			explanation = "(some counterexample)"
		}
	}
	fmt.Fprintf(&b, "end %s.Proposal\nopen %s %s.Proposal\n", ns, ns, ns)
	b.WriteString("def main (args : List String) : IO UInt32 := do\n")
	if endpoint.Image != nil {
		b.WriteString("  let image :: args := args | throw <| IO.userError \"supply the endpoint image before the retry policy\"\n")
		b.WriteString("  let _ ← Koto.EndpointImage.replay ")
		lang.WriteSourceBytes(&b, endpoint.Source)
		b.WriteString(" Koto.BranchCertificate.target [image]\n")
	}
	fmt.Fprintf(&b, "  Koto.RetryRequest.replayExplained graph entry maximum retryCredit %s args\n", explanation)
	return b.String()
}
