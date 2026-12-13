// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"context"
	"fmt"
	"slices"

	"code.hybscloud.com/koto/internal/verify"
)

// PoolInput names committed actors in order. The pause starts after this
// history. Each directed route keeps one slot even while empty.
type PoolInput struct {
	Format  string   `json:"format"`
	Slots   int      `json:"slots"`
	History []string `json:"history"`
	Paused  []string `json:"paused"`
}

type PoolMove struct {
	Next    int  `json:"next"`
	Optimal bool `json:"optimal"`
}

type PoolCut struct {
	Phase     []int       `json:"phase"`
	Depth     []int       `json:"depth"`
	Remaining *int        `json:"remaining"` // nil means arbitrarily many commits
	Moves     []*PoolMove `json:"moves"`     // participant order, nil when unavailable
}

// PoolKey identifies what a participant sees before a commit.
type PoolKey struct {
	Actor int `json:"actor"`
	Phase int `json:"phase"`
	Depth int `json:"depth"`
}

type PoolReport struct {
	Format       string          `json:"format"`
	Participants []Input         `json:"participants"`
	Routes       []DirectedRoute `json:"routes"`
	Input        PoolInput       `json:"input"`
	Cuts         []PoolCut       `json:"cuts"`
	// A nil threshold means the exact depth of the next queue is insufficient.
	// Obstruction is a cut where the preceding threshold fails, or where
	// even the exact depth fails. At threshold zero there is no obstruction.
	Threshold   *int            `json:"threshold"`
	Withhold    []PoolKey       `json:"withhold"`
	Obstruction *int            `json:"obstruction"`
	Proof       verify.Evidence `json:"proof"`
	probe       *poolProbe
	shared      *sharedProbe
}

type pool struct {
	net     network
	layout  queueLayout
	slots   int
	history []int
	paused  []int
}

// A cursor carries the spare count through a history. Graph exploration
// reconstructs it once per expanded cut and shares it across all actors.
type poolCursor struct {
	PoolCut
	free int
}

func (p pool) cursor(cut PoolCut) poolCursor {
	free := p.slots
	for _, depth := range cut.Depth {
		free -= max(1, depth)
	}
	return poolCursor{cut, free}
}

func (p pool) start(ctx context.Context) (poolCursor, error) {
	cut := p.cursor(PoolCut{
		Phase: make([]int, len(p.net.roles)),
		Depth: make([]int, len(p.layout.edges)),
	})
	for i, actor := range p.history {
		if err := ctx.Err(); err != nil {
			return poolCursor{}, err
		}
		u, ok := p.step(cut, actor)
		if !ok {
			return poolCursor{}, fmt.Errorf("history[%d]: %s cannot commit at phase %d with depths %v", i, p.net.roles[actor].Name, cut.Phase[actor], cut.Depth)
		}
		cut = u
	}
	return cut, nil
}

// The same directed lane supplies the capacity check and the local observation.
func (p pool) operation(i, j int) (lane int, send bool) {
	ep := p.net.endpoints[i]
	peer := ep.peers[j]
	if ep.Session[j].Send {
		return p.layout.index[route{i, peer}], true
	}
	return p.layout.index[route{peer, i}], false
}

// Each lane keeps its first slot. Only bits beyond the first draw on
// the shared pool. Test availability before copying the successor.
func (p pool) step(cut poolCursor, i int) (poolCursor, bool) {
	j := cut.Phase[i]
	lane, send := p.operation(i, j)
	d, free := cut.Depth[lane], cut.free
	delta := 1
	if send {
		if d > 0 {
			if free == 0 {
				return poolCursor{}, false
			}
			free--
		}
	} else {
		if d == 0 {
			return poolCursor{}, false
		}
		if d > 1 {
			free++
		}
		delta = -1
	}
	u := PoolCut{Phase: slices.Clone(cut.Phase), Depth: slices.Clone(cut.Depth)}
	u.Phase[i] = (j + 1) % len(p.net.endpoints[i].Session)
	u.Depth[lane] += delta
	return poolCursor{u, free}, true
}

// Entry k records the first move reaching cut k+1. The root has no parent.
type discovery struct {
	parent int
	actor  int
}

// Explore every legal order, including choices a controller will later
// suppress. A new policy can therefore be installed after any such prefix.
func (p pool) explore(ctx context.Context) ([]PoolCut, []discovery, error) {
	root, err := p.start(ctx)
	if err != nil {
		return nil, nil, err
	}
	rows := []PoolCut{root.PoolCut}
	var tree []discovery
	key := func(s PoolCut) string { return fmt.Sprint(s.Phase, s.Depth) }
	index := map[string]int{key(root.PoolCut): 0}
	for at := 0; at < len(rows); at++ {
		if err := ctx.Err(); err != nil {
			return nil, nil, err
		}
		cut := p.cursor(rows[at])
		moves := make([]*PoolMove, len(p.net.roles))
		rows[at].Moves = moves
		for i := range p.net.roles {
			if slices.Contains(p.paused, i) {
				continue
			}
			u, ok := p.step(cut, i)
			if !ok {
				continue
			}
			k := key(u.PoolCut)
			j, seen := index[k]
			if !seen {
				j = len(rows)
				index[k] = j
				rows = append(rows, u.PoolCut)
				tree = append(tree, discovery{at, i})
			}
			moves[i] = &PoolMove{Next: j}
		}
	}
	return rows, tree, nil
}

// Remove sinks backwards. A row gets a finite rank once all its successors
// have one. The remaining subgraph has an infinite continuation from each row.
func rankCuts(rows []PoolCut) {
	prev := make([][]int, len(rows))
	left := make([]int, len(rows))
	best := make([]int, len(rows))
	var ready []int
	for i, r := range rows {
		for _, m := range r.Moves {
			if m == nil {
				continue
			}
			prev[m.Next] = append(prev[m.Next], i)
			left[i]++
		}
		if left[i] == 0 {
			ready = append(ready, i)
		}
	}
	for len(ready) > 0 {
		i := ready[0]
		ready = ready[1:]
		rows[i].Remaining = &best[i]
		for _, j := range prev[i] {
			best[j] = max(best[j], 1+best[i])
			left[j]--
			if left[j] == 0 {
				ready = append(ready, j)
			}
		}
	}
}

func (p pool) key(s PoolCut, i int) PoolKey {
	j := s.Phase[i]
	lane, _ := p.operation(i, j)
	return PoolKey{i, j, s.Depth[lane]}
}

// For the same actor and phase, depths d and b first look different at
// threshold 1+min(d,b). Equal depths cannot be separated. Take the maximum
// over bad alternatives, the minimum over enabled actors, then the maximum
// over cuts. No search over controllers or candidate thresholds is needed.
// Return one losing cut for each withheld key.
func (p pool) policy(r *PoolReport) map[PoolKey]int {
	rankCuts(r.Cuts)
	var bad []PoolKey
	witness := make(map[PoolKey]int)
	deepest := make(map[[2]int]int)
	for i, s := range r.Cuts {
		for actor, m := range s.Moves {
			if m == nil {
				continue
			}
			a, b := s.Remaining, r.Cuts[m.Next].Remaining
			m.Optimal = a == nil && b == nil || a != nil && b != nil && *a == *b+1
			if m.Optimal {
				continue
			}
			k := p.key(s, actor)
			if _, exists := witness[k]; !exists {
				bad = append(bad, k)
				witness[k] = i
				pos := [2]int{actor, k.Phase}
				deepest[pos] = max(deepest[pos], k.Depth)
			}
		}
	}

	var stranded []int
	threshold := 0
	for i, s := range r.Cuts {
		enabled, possible := false, false
		var least int
		for actor, m := range s.Moves {
			if m == nil {
				continue
			}
			enabled = true
			key := p.key(s, actor)
			if _, loses := witness[key]; loses {
				continue
			}
			var need int
			if b, ok := deepest[[2]int{actor, key.Phase}]; ok {
				need = 1 + min(key.Depth, b)
			}
			if !possible || need < least {
				least = need
			}
			possible = true
		}
		if enabled && !possible {
			stranded = append(stranded, i)
			continue
		}
		if least > threshold {
			threshold = least
			r.Obstruction = &i
		}
	}
	if len(stranded) != 0 {
		r.Obstruction = new(stranded[0])
		r.Withhold = bad
		r.probe = p.findProbe(r.Cuts, stranded, witness)
		if r.probe == nil {
			r.shared = p.findShared(r.Cuts, stranded)
		}
		return witness
	}
	r.Threshold = &threshold
	r.Withhold = []PoolKey{}
	// Several depths can become indistinguishable. Keep the first
	// losing occurrence as the witness for the entire class.
	clipped := make(map[PoolKey]int)
	for _, raw := range bad {
		key := raw
		key.Depth = min(raw.Depth, threshold)
		if _, exists := clipped[key]; !exists {
			r.Withhold = append(r.Withhold, key)
			clipped[key] = witness[raw]
		}
	}
	return clipped
}

func PreparePool(ctx context.Context, path, inputPath string) (PoolReport, string, error) {
	var input PoolInput
	if _, err := readJSON(inputPath, &input); err != nil {
		return PoolReport{}, "", err
	}
	if input.Format != "koto/pool/1" {
		return PoolReport{}, "", fmt.Errorf("%s: expected koto/pool/1", inputPath)
	}
	net, roles, err := recurringQueues(path)
	if err != nil {
		return PoolReport{}, "", err
	}
	p := pool{net: net, layout: layout(net), slots: input.Slots}
	if p.slots < len(p.layout.edges) {
		return PoolReport{}, "", fmt.Errorf("pool requires at least one slot for each of %d routes", len(p.layout.edges))
	}
	report := PoolReport{Format: "koto/pool-result/1", Input: input}
	names := make(map[string]int, len(net.roles))
	for i, r := range net.roles {
		names[r.Name] = i
		report.Participants = append(report.Participants, Input{r.Name, r.Source, net.endpoints[i].hash})
	}
	for _, edge := range p.layout.edges {
		report.Routes = append(report.Routes, DirectedRoute{net.roles[edge[0]].Name, net.roles[edge[1]].Name})
	}
	for j, actor := range input.History {
		i, ok := names[actor]
		if !ok {
			return PoolReport{}, "", fmt.Errorf("history[%d]: unknown participant %q", j, actor)
		}
		p.history = append(p.history, i)
	}
	for j, actor := range input.Paused {
		i, ok := names[actor]
		if !ok || slices.Contains(p.paused, i) {
			return PoolReport{}, "", fmt.Errorf("paused[%d]: unknown or repeated participant %q", j, actor)
		}
		p.paused = append(p.paused, i)
	}
	rows, tree, err := p.explore(ctx)
	if err != nil {
		return PoolReport{}, "", err
	}
	report.Cuts = rows
	witnesses := p.policy(&report)
	return report, p.certificate(roles, report, tree, witnesses), nil
}
