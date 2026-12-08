// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"fmt"
	"slices"
	"strings"
)

type retryWitness struct{ prefix, cycle []retryEdge }

// A predecessor records the particular walk that improved this state's cost.
// Replacing the best walk later must preserve that walk for its successors.
type retryWalk struct {
	state, spent int
	previous     *retryWalk
}

func (w *retryWalk) since(start *retryWalk) []retryEdge {
	var steps []retryEdge
	for ; w != start; w = w.previous {
		steps = append(steps, retryEdge{w.spent - w.previous.spent, w.state})
	}
	slices.Reverse(steps)
	return steps
}

// Until an improving walk revisits one of its states, every retained walk is
// simple. At a revisit the intervening cycle has positive cost. At a fixed
// point each best cost is attained and bounds every path to that state.
func (p *retryPolicy) counterexample(credit uint64) *retryWitness {
	start := &retryWalk{state: p.entry}
	best := make([]*retryWalk, len(p.rows))
	best[p.entry] = start
	largest := start
	queue := []*retryWalk{start}
	for len(queue) > 0 {
		current := queue[0]
		queue = queue[1:]
		if current != best[current.state] {
			continue
		}
		for _, edge := range p.rows[current.state] {
			spent := current.spent + edge.cost
			old := best[edge.target]
			if old != nil && old.spent >= spent {
				continue
			}
			next := &retryWalk{edge.target, spent, current}
			if old != nil {
				for ancestor := current; ancestor != nil; ancestor = ancestor.previous {
					if ancestor.state == edge.target {
						return &retryWitness{ancestor.since(start), next.since(ancestor)}
					}
				}
			}
			best[edge.target] = next
			queue = append(queue, next)
			if spent > largest.spent {
				largest = next
			}
		}
	}
	if uint64(largest.spent) > credit {
		return &retryWitness{prefix: largest.since(start)}
	}
	return nil
}

func (w *retryWitness) writeLean(b *strings.Builder, states int) {
	edge := func(e retryEdge) string { return fmt.Sprintf("(%d,%d)", e.cost, e.target) }
	fmt.Fprintf(b, "def counterexample : RetryWitness.Evidence %d := ", states)
	if len(w.cycle) == 0 {
		fmt.Fprintf(b, ".path %s\n", list(w.prefix, edge))
	} else {
		fmt.Fprintf(b, ".cycle %s %s\n", list(w.prefix, edge), list(w.cycle, edge))
	}
	b.WriteString(`theorem witness_checked : counterexample.valid graph entry = true := by decide
theorem witness_runs (r : Nat) : ∃ ps es, RetryWitness.Realizes loans cutEnd graph entry counterexample r ps es :=
  RetryWitness.realizes per_packet (by decide) witness_checked r
theorem over_budget : RetryWitness.Overrun loans cutEnd graph entry cutEvents retryLimit retryCredit counterexample :=
  RetryWitness.overrun inherited_credit per_packet (by decide) witness_checked (by decide)
theorem rejected : ¬ Cutover.Progress.Fits loans cutEnd (RetryPolicy.edges graph) entry cutEvents retryLimit :=
  over_budget.not_fits
#print axioms witness_runs
#print axioms over_budget
#print axioms rejected
`)
	if len(w.cycle) != 0 {
		b.WriteString(`theorem unbounded : maximum = none := RetryWitness.unbounded loans per_packet (by decide) witness_checked
#print axioms unbounded
`)
	}
}
