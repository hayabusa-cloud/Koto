// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"
)

// A probe refines a single withheld key. Any threshold in (lo, hi]
// works. Permit the lower range when below is true, the upper otherwise.
type poolProbe struct {
	key    PoolKey
	route  *int // nil selects the worker's spare count
	below  bool
	lo, hi int
}

// Only an optimal move at every stranded cut can cover them all.
// Prefer a queue incident to the player over a shared observation.
func (p pool) findProbe(rows []PoolCut, stranded []int, witness map[PoolKey]int) *poolProbe {
	first := rows[stranded[0]]
	var shared *poolProbe
actors:
	for i, move := range first.Moves {
		if move == nil || !move.Optimal {
			continue
		}
		key := p.key(first, i)
		for _, at := range stranded[1:] {
			s := rows[at]
			if m := s.Moves[i]; m == nil || !m.Optimal || p.key(s, i) != key {
				continue actors
			}
		}
		// One witness justified the original refusal. The comparison
		// must separate the stranded cuts from every losing occurrence.
		separate := func(read func(PoolCut) int) *poolProbe {
			low := read(first)
			high := low
			for _, at := range stranded[1:] {
				d := read(rows[at])
				low, high = min(low, d), max(high, d)
			}
			lost := read(rows[witness[key]])
			minLoss, maxLoss := lost, lost
			for _, s := range rows {
				if m := s.Moves[i]; m != nil && !m.Optimal && p.key(s, i) == key {
					d := read(s)
					minLoss, maxLoss = min(minLoss, d), max(maxLoss, d)
				}
			}
			if high < minLoss {
				return &poolProbe{key: key, below: true, lo: high, hi: minLoss}
			}
			if maxLoss < low {
				return &poolProbe{key: key, lo: maxLoss, hi: low}
			}
			return nil
		}
		next, _ := p.operation(i, key.Phase)
		for lane, edge := range p.layout.edges {
			if lane == next || edge[0] != i && edge[1] != i {
				continue
			}
			if q := separate(func(s PoolCut) int { return s.Depth[lane] }); q != nil {
				q.route = new(lane)
				return q
			}
		}
		if shared == nil {
			shared = separate(func(s PoolCut) int { return p.cursor(s).free })
		}
	}
	return shared
}

func (r PoolReport) comparison(route *int, below bool, t int) string {
	if route == nil {
		switch {
		case below && t == 1:
			return "the worker has no spare slots"
		case below:
			return fmt.Sprintf("the worker has fewer than %d spare slots", t)
		case t == 1:
			return "the worker has a spare slot"
		default:
			return fmt.Sprintf("the worker has at least %d spare slots", t)
		}
	}
	lane := r.Routes[*route]
	subject := fmt.Sprintf("the queue from %q to %q", lane.Sender, lane.Recipient)
	switch {
	case below && t == 1:
		return subject + " is empty"
	case below:
		return fmt.Sprintf("%s holds fewer than %d bits", subject, t)
	case t == 1:
		return subject + " is nonempty"
	default:
		return fmt.Sprintf("%s holds at least %d bits", subject, t)
	}
}

func (r PoolReport) question(q *sharedProbe) string {
	t := q.lo + 1
	switch len(q.routes) {
	case 0:
		return r.comparison(nil, true, t)
	case 1:
		return r.comparison(&q.routes[0], true, t)
	}
	a, b := r.Routes[q.routes[0]], r.Routes[q.routes[1]]
	queues := fmt.Sprintf("the queues from %q to %q and from %q to %q", a.Sender, a.Recipient, b.Sender, b.Recipient)
	if t == 1 {
		return queues + " are both empty"
	}
	return fmt.Sprintf("%s together hold fewer than %d bits", queues, t)
}

// LocalHint describes an alternative with a stronger observation.
// It is only shown after replay of the negative certificate.
func (r PoolReport) LocalHint() string {
	const keep = " Keep all other refusals."
	at := func(k PoolKey) string {
		return fmt.Sprintf("%q at phase %d and next depth %d", r.Participants[k.Actor].Name, k.Phase, k.Depth)
	}
	if q := r.probe; q != nil {
		return "\nWith one extra check, allow " + at(q.key) + " when " + r.comparison(q.route, q.below, q.lo+1) + "." + keep
	}
	q := r.shared
	if q == nil {
		return ""
	}
	var b strings.Builder
	if len(q.conflicts) != 0 {
		b.WriteString("\nOne more reading is insufficient, even with the exact depth of any fixed queue or the exact spare count.")
	}
	fmt.Fprintf(&b, "\nFor the decisions below, have the worker check whether %s.", r.question(q))
	for _, k := range q.below {
		fmt.Fprintf(&b, "\nIf yes, allow %s.", at(k))
	}
	for _, k := range q.atLeast {
		fmt.Fprintf(&b, "\nIf no, allow %s.", at(k))
	}
	b.WriteString(keep)
	return b.String()
}
