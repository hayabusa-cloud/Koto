// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

// The same question can change several decisions. The two cuts
// witness failure immediately outside the working interval (lo, hi].
type sharedProbe struct {
	routes         []int           // zero for spares, one depth, or the sum of two
	conflicts      []inputConflict // route order followed by the spare count
	lo, hi         int
	left, right    int
	below, atLeast []PoolKey
}

func (p pool) findShared(rows []PoolCut, stranded []int) *sharedProbe {
	// Try the count already maintained by the worker before asking
	// for the depth of a route that may belong to another player.
	if q := p.splitCuts(rows, stranded, func(s PoolCut) int { return p.cursor(s).free }); q != nil {
		return q
	}
	for i := range p.layout.edges {
		if q := p.splitCuts(rows, stranded, func(s PoolCut) int { return s.Depth[i] }); q != nil {
			q.routes = []int{i}
			return q
		}
	}
	return p.findPair(rows, stranded)
}

// A single reading fails even at full precision when every optimal
// move at a live cut has an indistinguishable losing occurrence.
type inputConflict struct {
	at     int
	losses []int
}

func (p pool) conflict(rows []PoolCut, stranded []int, read func(PoolCut) int) inputConflict {
	type observation struct {
		PoolKey
		value int
	}
	loss := make(map[observation]int)
	for at, s := range rows {
		x := read(s)
		for i, m := range s.Moves {
			if m != nil && !m.Optimal {
				loss[observation{p.key(s, i), x}] = at
			}
		}
	}
	var losses []int
cuts:
	for _, at := range stranded {
		s := rows[at]
		x := read(s)
		losses = losses[:0]
		for i, m := range s.Moves {
			if m != nil && m.Optimal {
				other, ok := loss[observation{p.key(s, i), x}]
				if !ok {
					continue cuts
				}
				losses = append(losses, other)
			}
		}
		return inputConflict{at, losses}
	}
	return inputConflict{}
}

// If a second depth agrees on all the same witnesses, even the
// exact pair cannot help. Otherwise the sum still needs checking.
func (c inputConflict) persists(rows []PoolCut, lane int) bool {
	for _, other := range c.losses {
		if rows[c.at].Depth[lane] != rows[other].Depth[lane] {
			return false
		}
	}
	return len(c.losses) != 0
}

func (p pool) findPair(rows []PoolCut, stranded []int) *sharedProbe {
	clashes := make([]inputConflict, len(p.layout.edges))
	for i := range clashes {
		clashes[i] = p.conflict(rows, stranded, func(s PoolCut) int { return s.Depth[i] })
	}
	for i := range clashes {
		for j := i + 1; j < len(clashes); j++ {
			if clashes[i].persists(rows, j) || clashes[j].persists(rows, i) {
				continue
			}
			// Distinct depths sum to at most the pool's total charge.
			q := p.splitCuts(rows, stranded, func(s PoolCut) int { return s.Depth[i] + s.Depth[j] })
			if q == nil {
				continue
			}
			q.routes = []int{i, j}
			// A failed comparison need not exclude the exact reading.
			// Claim necessity only when we can witness every failure.
			for _, c := range clashes {
				if len(c.losses) == 0 {
					return q
				}
			}
			spare := p.conflict(rows, stranded, func(s PoolCut) int { return p.cursor(s).free })
			if len(spare.losses) != 0 {
				q.conflicts = append(clashes, spare)
			}
			return q
		}
	}
	return nil
}

func (p pool) splitCuts(rows []PoolCut, stranded []int, read func(PoolCut) int) *sharedProbe {
	// The losses of a key may occur anywhere in the reachable graph.
	type bounds struct{ low, high int }
	loss := make(map[PoolKey]bounds)
	for _, s := range rows {
		x := read(s)
		for i, m := range s.Moves {
			if m == nil || m.Optimal {
				continue
			}
			k := p.key(s, i)
			b, ok := loss[k]
			if !ok {
				b = bounds{x, x}
			}
			loss[k] = bounds{min(b.low, x), max(b.high, x)}
		}
	}

	// At a stranded cut every optimal key has a loss. For reading x
	// that key can cover thresholds in (high, x] or (x, low]. The
	// union over all keys is an interval since both halves meet at x.
	q := &sharedProbe{}
	for j, at := range stranded {
		s := rows[at]
		x := read(s)
		l, h := x, x
		for i, m := range s.Moves {
			if m != nil && m.Optimal {
				b := loss[p.key(s, i)]
				l, h = min(l, b.high), max(h, b.low)
			}
		}
		if j == 0 || l > q.lo {
			q.lo, q.left = l, at
		}
		if j == 0 || h < q.hi {
			q.hi, q.right = h, at
		}
		if q.lo >= q.hi {
			return nil
		}
	}

	// Select one covering permission per cut on each side it can
	// occupy. The same two lists then work for the entire interval.
	used := make(map[PoolKey]bool)
	for _, at := range stranded {
		s := rows[at]
		x := read(s)
		below, above := x < q.hi, q.lo < x
		for i, m := range s.Moves {
			if m == nil || !m.Optimal {
				continue
			}
			k := p.key(s, i)
			b := loss[k]
			switch {
			case below && q.hi <= b.low:
				below = false
				if !used[k] {
					q.below = append(q.below, k)
				}
			case above && b.high <= q.lo:
				above = false
				if !used[k] {
					q.atLeast = append(q.atLeast, k)
				}
			default:
				continue
			}
			used[k] = true
			if !below && !above {
				break
			}
		}
	}
	return q
}
