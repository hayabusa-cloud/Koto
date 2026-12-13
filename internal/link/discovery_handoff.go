// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"slices"
)

// Handoff holds only the listed publications until all listed withdrawals
// take effect. Each event names an incarnation in the checked batch.
type Handoff struct {
	WaitFor []discoveryEvent `json:"wait_for"`
	Hold    []discoveryEvent `json:"hold"`

	updates     []Offer
	left, right sideProof
}

type sideProof struct {
	cut  []string
	pack []challenge
}

type challenge struct {
	support []string
	other   *Assignment
}

// A row is either standing or charged to exactly one membership event.
type row struct {
	offer Offer
	event string
}

func (p discoveryPolicy) handoff(host string, kinds map[string]offerKind, book []Offer) (*Handoff, error) {
	seen := make(map[string]bool)
	for _, e := range p.Handoff {
		if seen[e.ID] {
			return nil, fmt.Errorf("multiple changes for %q in one batch", e.ID)
		}
		seen[e.ID] = true
	}
	next := p
	next.Events = slices.Concat(p.Events, p.Handoff)
	end, err := next.replay(kinds)
	if err != nil {
		return nil, err
	}
	// Each ID changes once. Replay puts precisely those tickets first,
	// in reverse order, including the tombstones for withdrawals.
	h := &Handoff{updates: slices.Clone(end[:len(p.Handoff)])}
	slices.Reverse(h.updates)
	withdraw := make(map[string]bool)
	for _, t := range h.updates {
		withdraw[t.ID] = t.Kind == ""
	}
	var rows []row
	for _, t := range book {
		if t.Kind != "" {
			r := row{offer: t}
			if withdraw[t.ID] {
				r.event = t.ID
			}
			rows = append(rows, r)
		}
	}
	// Publishing a spare makes its original occupied row redundant
	// for closed sets. Only the spare can end a path at that kind.
	for _, t := range h.updates {
		if t.Kind != "" {
			rows = append(rows, row{offer: t, event: t.ID})
		}
	}
	h.WaitFor, h.left, err = p.minimumSide(host, kinds, rows, withdraw, true)
	if err != nil {
		return nil, err
	}
	h.Hold, h.right, err = p.minimumSide(host, kinds, rows, withdraw, false)
	if err != nil {
		return nil, err
	}
	return h, nil
}

// Charge one unit for each changing offer on this side. A path follows a
// displaced client to its alternatives. Reaching a spare or the original
// host gives a full alternate assignment. A finite cut removes that option.
func (p discoveryPolicy) minimumSide(host string, kinds map[string]offerKind, rows []row, withdraw map[string]bool, retiring bool) ([]discoveryEvent, sideProof, error) {
	const start, sink = 0, 1
	index := map[string]int{host: sink}
	for i, k := range p.Kinds {
		index[k.Name] = i + 2
	}
	offset := len(p.Kinds) + 2
	g := newOfferGraph(offset + len(rows))
	inf := len(p.Handoff) + 1
	for _, name := range p.Accepts {
		g.add(start, index[name], inf)
	}
	charged := func(r row) bool { return r.event != "" && withdraw[r.event] == retiring }
	for i, r := range rows {
		cost := inf
		if charged(r) {
			cost = 1
		}
		g.add(index[r.offer.Kind], offset+i, cost)
		if r.offer.Vacant {
			g.add(offset+i, sink, inf)
			continue
		}
		for _, name := range kinds[r.offer.Kind].Accepts {
			g.add(offset+i, index[name], inf)
		}
	}
	flow := 0
	for g.path(start, sink, false) {
		if flow == inf-1 {
			return nil, sideProof{}, fmt.Errorf("the final roster does not force %q", host)
		}
		for v := sink; v != start; {
			e := g.parent[v]
			g.edges[e].capacity--
			g.edges[e^1].capacity++
			v = g.edges[e^1].to
		}
		flow++
	}
	pick := make(map[string]bool)
	var room []Offer
	for i, r := range rows {
		if charged(r) && g.parent[index[r.offer.Kind]] >= 0 && g.parent[offset+i] < 0 {
			pick[r.event] = true
		} else {
			room = append(room, r.offer)
		}
	}
	selected := make([]discoveryEvent, 0, flow)
	for _, e := range p.Handoff {
		if pick[e.ID] {
			selected = append(selected, e)
		}
	}
	decision := p.decide(host, kinds, room, false)
	if !decision.Forced || len(selected) != flow {
		return nil, sideProof{}, fmt.Errorf("cannot certify the selected events")
	}
	proof := sideProof{cut: decision.Protected}
	// Decompose the final integral flow. Augmenting paths themselves
	// can use reverse edges and need not be disjoint.
	for range flow {
		if !g.path(start, sink, true) {
			return nil, sideProof{}, fmt.Errorf("cannot reconstruct the participation bound")
		}
		used := make(map[string]bool)
		for v := sink; v != start; {
			if v >= offset && charged(rows[v-offset]) {
				used[rows[v-offset].event] = true
			}
			e := g.parent[v]
			g.edges[e^1].capacity--
			v = g.edges[e^1].to
		}
		var c challenge
		room = room[:0]
		for _, r := range rows {
			if charged(r) {
				if !used[r.event] {
					continue
				}
				c.support = append(c.support, r.event)
			}
			room = append(room, r.offer)
		}
		c.other = p.decide(host, kinds, room, false).Alternative
		if c.other == nil {
			return nil, sideProof{}, fmt.Errorf("cannot exhibit the conflicting assignment")
		}
		proof.pack = append(proof.pack, c)
	}
	return selected, proof, nil
}

// Edges come in forward/reverse pairs. Reverse capacity records flow.
type offerEdge struct{ to, capacity int }
type offerGraph struct {
	out           [][]int
	edges         []offerEdge
	parent, queue []int
}

func newOfferGraph(n int) offerGraph {
	return offerGraph{out: make([][]int, n), parent: make([]int, n), queue: make([]int, 0, n)}
}

func (g *offerGraph) add(from, to, capacity int) {
	e := len(g.edges)
	g.edges = append(g.edges, offerEdge{to, capacity}, offerEdge{from, 0})
	g.out[from] = append(g.out[from], e)
	g.out[to] = append(g.out[to], e+1)
}

// On failure, parent identifies the reachable side of the cut.
func (g *offerGraph) path(start, sink int, decompose bool) bool {
	for i := range g.parent {
		g.parent[i] = -1
	}
	g.parent[start] = 0
	g.queue = append(g.queue[:0], start)
	for head := 0; head < len(g.queue); head++ {
		for _, e := range g.out[g.queue[head]] {
			v := g.edges[e].to
			if g.parent[v] >= 0 {
				continue
			}
			if decompose {
				if e%2 != 0 || g.edges[e^1].capacity == 0 {
					continue
				}
			} else if g.edges[e].capacity == 0 {
				continue
			}
			g.parent[v] = e
			if v == sink {
				return true
			}
			g.queue = append(g.queue, v)
		}
	}
	return false
}
