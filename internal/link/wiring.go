// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"slices"

	"code.hybscloud.com/koto/internal/lang"
)

const unbound = -1

type slot struct {
	role, action int
	payload      lang.Type
	hint         int
}

type wiringProof struct {
	// In declaration order, one receiver index per send and one rank per action.
	receiver []int
	ranks    [][]int
}

func inferPeers(endpoints []endpoint, roles []Role) (*wiringProof, error) {
	if !slices.ContainsFunc(endpoints, func(e endpoint) bool { return slices.Contains(e.peers, unbound) }) {
		return nil, nil
	}
	var sends, receives []slot
	for i, e := range endpoints {
		for j, action := range e.Program.Session {
			s := slot{i, j, action.Type, e.peers[j]}
			if action.Send {
				sends = append(sends, s)
			} else {
				receives = append(receives, s)
			}
		}
	}
	if len(sends) != len(receives) {
		return nil, fmt.Errorf("no complete peer wiring: %d sends and %d receives", len(sends), len(receives))
	}
	edges := make([][]int, len(sends))
	for i, s := range sends {
		for j, r := range receives {
			if s.role != r.role && s.payload == r.payload &&
				(s.hint == unbound || s.hint == r.role) && (r.hint == unbound || r.hint == s.role) {
				edges[i] = append(edges[i], j)
			}
		}
	}
	mate, err := matchSlots(edges, sends, roles)
	if err != nil {
		return nil, err
	}
	// Contract the chosen pairs. An edge to another pair can replace a
	// matched edge exactly when an alternating cycle can bring it back.
	rank := componentRanks(edges, mate)
	chosen := make([]int, len(sends))
	for j, i := range mate {
		chosen[i] = j
	}
	ambiguous := func(s slot, a, b int) error {
		return fmt.Errorf("role %q action %d: ambiguous peer (%q or %q); specify a peer in the manifest", roles[s.role].Name, s.action+1, roles[a].Name, roles[b].Name)
	}
	for i, candidates := range edges {
		for _, j := range candidates {
			k := mate[j]
			if rank[i] != rank[k] {
				continue
			}
			if receives[chosen[i]].role != receives[j].role {
				return nil, ambiguous(sends[i], receives[chosen[i]].role, receives[j].role)
			}
			if sends[k].role != sends[i].role {
				return nil, ambiguous(receives[j], sends[k].role, sends[i].role)
			}
		}
	}
	ranks := make([][]int, len(endpoints))
	for i, e := range endpoints {
		ranks[i] = make([]int, len(e.peers))
	}
	for i, s := range sends {
		r := receives[chosen[i]]
		endpoints[s.role].peers[s.action], endpoints[r.role].peers[r.action] = r.role, s.role
		ranks[s.role][s.action], ranks[r.role][r.action] = rank[i], rank[i]
	}
	return &wiringProof{chosen, ranks}, nil
}

// matchSlots extends a one-to-one partial matching by one send at a time.
// mate[j] is the send currently paired with receive j.
func matchSlots(edges [][]int, sends []slot, roles []Role) ([]int, error) {
	mate := make([]int, len(edges))
	for j := range mate {
		mate[j] = unbound
	}
	seen := make([]int, len(mate))
	var augment func(int, int) bool
	augment = func(i, round int) bool {
		for _, j := range edges[i] {
			if seen[j] == round {
				continue
			}
			seen[j] = round
			if mate[j] == unbound || augment(mate[j], round) {
				mate[j] = i
				return true
			}
		}
		return false
	}
	for i, s := range sends {
		if !augment(i, i+1) {
			return nil, fmt.Errorf("no complete peer wiring: cannot match all sends through role %q action %d (%s) under the declared peer hints", roles[s.role].Name, s.action+1, s.payload)
		}
	}
	return mate, nil
}

// Tarjan's algorithm finishes sink components first. Reversing their
// numbers gives a nondecreasing rank on every compatible edge.
func componentRanks(edges [][]int, mate []int) []int {
	discovered := make([]int, len(edges))
	low := make([]int, len(edges))
	active := make([]bool, len(edges))
	rank := make([]int, len(edges))
	var stack []int
	time, components := 0, 0
	var visit func(int)
	visit = func(i int) {
		time++
		discovered[i], low[i] = time, time
		stack = append(stack, i)
		active[i] = true
		for _, j := range edges[i] {
			k := mate[j]
			if discovered[k] == 0 {
				visit(k)
				low[i] = min(low[i], low[k])
			} else if active[k] {
				low[i] = min(low[i], discovered[k])
			}
		}
		if low[i] == discovered[i] {
			for {
				k := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				active[k], rank[k] = false, components
				if k == i {
					break
				}
			}
			components++
		}
	}
	for i := range edges {
		if discovered[i] == 0 {
			visit(i)
		}
	}
	for i := range rank {
		rank[i] = components - 1 - rank[i]
	}
	return rank
}
