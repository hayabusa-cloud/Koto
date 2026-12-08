// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"context"
	"fmt"
	"slices"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

// A fixed route must keep its old width. All other widths at least Minimum
// preserve the labeled executions and stopped states of the residual room.
type LiveRoute struct {
	DirectedRoute
	Old     int          `json:"old_slots"`
	Queued  []lang.Value `json:"queued"`
	Minimum int          `json:"minimum_slots"`
	Fixed   bool         `json:"fixed"`
}

type ResizeReport struct {
	Format        string           `json:"format"`
	Participants  []Input          `json:"participants"`
	Positions     map[string]int   `json:"positions"`
	Routes        []LiveRoute      `json:"routes"`
	Authorization *ProgressGuard   `json:"authorization,omitempty"`
	Monitor       *CapacityMonitor `json:"monitor,omitempty"`
	Proof         verify.Evidence  `json:"proof"`
}

// A guard uses participant indices from the report. Every clause needs one
// threshold met by a committed position from this installation.
type ProgressGuard struct {
	Slots        []int                 `json:"proposed_slots"`
	Maximum      []int                 `json:"maximum_positions"`
	Requirements [][]ProgressThreshold `json:"requirements"`
}

type ProgressThreshold struct {
	Role     int `json:"role"`
	Position int `json:"position"`
}

type capacityInput struct {
	Default int `json:"default_slots"`
	Routes  []struct {
		DirectedRoute
		Slots *int `json:"slots"`
	} `json:"routes"`
}

type cutFile struct {
	capacityInput
	Format    string         `json:"format"`
	Positions map[string]int `json:"positions"`
	Proposed  *capacityInput `json:"proposed"`
	Monitor   bool           `json:"monitor"`
}

type capacities struct {
	uniform   int
	overrides map[route]int
}

type cutSpec struct {
	capacities
	raw       []byte
	positions []int
	proposed  *capacities
	monitor   bool
}

func (c capacities) width(r route) int {
	if width, ok := c.overrides[r]; ok {
		return width
	}
	return c.uniform
}

func readCut(path string, net network) (cutSpec, error) {
	var input cutFile
	raw, err := readJSON(path, &input)
	if err != nil {
		return cutSpec{}, err
	}
	if input.Format != "koto/fifo-cut/1" || input.Default < 0 {
		return cutSpec{}, fmt.Errorf("%s: expected format koto/fifo-cut/1 and a nonnegative default_slots", path)
	}
	c := cutSpec{positions: make([]int, len(net.roles)), monitor: input.Monitor, raw: raw}
	names := make(map[string]int, len(net.roles))
	for i, role := range net.roles {
		names[role.Name] = i
	}
	for name, turns := range input.Positions {
		i, ok := names[name]
		if !ok || turns < 0 {
			return c, fmt.Errorf("%s: invalid committed position %d for role %q", path, turns, name)
		}
		c.positions[i] = turns
	}
	c.capacities, err = input.capacityInput.resolve(names)
	if err != nil {
		return c, fmt.Errorf("%s: %w", path, err)
	}
	if input.Proposed != nil {
		proposed, err := input.Proposed.resolve(names)
		if err != nil {
			return c, fmt.Errorf("%s: proposed layout: %w", path, err)
		}
		c.proposed = &proposed
	}
	return c, nil
}

func (input capacityInput) resolve(names map[string]int) (capacities, error) {
	c := capacities{input.Default, make(map[route]int)}
	if input.Default < 0 {
		return c, fmt.Errorf("negative default_slots %d", input.Default)
	}
	for _, r := range input.Routes {
		a, sender := names[r.Sender]
		b, recipient := names[r.Recipient]
		edge := route{a, b}
		if !sender || !recipient || a == b || r.Slots == nil || *r.Slots < 0 {
			return c, fmt.Errorf("invalid width or role for route %q to %q", r.Sender, r.Recipient)
		}
		if _, exists := c.overrides[edge]; exists {
			return c, fmt.Errorf("repeated route %q to %q", r.Sender, r.Recipient)
		}
		c.overrides[edge] = *r.Slots
	}
	return c, nil
}

// Replay the requested local prefixes in the order of the old reference.
// A prefix that needs a missing send or dequeue cannot identify this cut.
func (net network) cutAt(c cutSpec, history []fifoTurn) (fifoState, error) {
	state := net.startFIFO()
	remaining := slices.Clone(c.positions)
	for _, e := range history {
		if remaining[e.actor] == 0 {
			continue
		}
		if turn, ok := state.step(e.actor, c.width); !ok || turn != e {
			return fifoState{}, fmt.Errorf("unreachable cut at %s turn %d", net.roles[e.actor].Name, c.positions[e.actor]-remaining[e.actor]+1)
		}
		remaining[e.actor]--
	}
	for i, missing := range remaining {
		if missing != 0 {
			return fifoState{}, fmt.Errorf("role %q can commit only %d of the requested %d turns", net.roles[i].Name, c.positions[i]-missing, c.positions[i])
		}
	}
	return state, nil
}

// Restart the preference after every turn. A round-robin pass can advance
// the receiver while a different role still has a newly enabled turn.
func postpone(ctx context.Context, s fifoState, width func(route) int, receiver int, sample func(fifoState, []fifoTurn)) ([]fifoTurn, error) {
	var turns []fifoTurn
	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		sample(s, turns)
		taken := false
		for i := range s.roles {
			if i == receiver {
				continue
			}
			if e, ok := s.step(i, width); ok {
				turns = append(turns, e)
				taken = true
				break
			}
		}
		if taken {
			continue
		}
		e, ok := s.step(receiver, width)
		if !ok {
			return turns, nil
		}
		turns = append(turns, e)
	}
}

// PrepareResize derives the complete intervals for the old room at a
// reachable cut. The caller checks the emitted certificate before use.
func PrepareResize(ctx context.Context, path, cutPath string) (ResizeReport, string, error) {
	net, err := load(path)
	if err != nil {
		return ResizeReport{}, "", err
	}
	c, err := readCut(cutPath, net)
	if err != nil {
		return ResizeReport{}, "", err
	}
	if err := ctx.Err(); err != nil {
		return ResizeReport{}, "", err
	}
	ref := net.fifo(c.width)
	cut, err := net.cutAt(c, ref.turns)
	if err != nil {
		return ResizeReport{}, "", err
	}
	edges := layout(net).edges
	report := ResizeReport{Format: "koto/fifo-resize/1", Positions: make(map[string]int), Routes: make([]LiveRoute, len(edges))}
	incoming := make([][]int, len(net.roles))
	for i, r := range net.roles {
		report.Participants = append(report.Participants, Input{r.Name, r.Source, net.endpoints[i].hash})
		report.Positions[r.Name] = c.positions[i]
	}
	for j, e := range edges {
		incoming[e[1]] = append(incoming[e[1]], j)
		queued := append([]lang.Value{}, cut.queues[e]...)
		report.Routes[j] = LiveRoute{DirectedRoute: DirectedRoute{net.roles[e[0]].Name, net.roles[e[1]].Name}, Old: c.width(e), Queued: queued}
	}
	var maximum []int
	if c.proposed != nil || c.monitor {
		maximum = make([]int, len(net.roles))
		for _, e := range ref.turns {
			maximum[e.actor]++
		}
	}
	var lastBad [][]int
	if c.proposed != nil {
		lastBad = make([][]int, len(net.roles))
		report.Authorization = &ProgressGuard{
			Slots: make([]int, len(edges)), Maximum: maximum,
		}
		for j, edge := range edges {
			report.Authorization.Slots[j] = c.proposed.width(edge)
		}
	}
	var samples []laneHistory
	if c.monitor {
		report.Monitor = &CapacityMonitor{Maximum: maximum, Routes: make([]RouteMonitor, len(edges))}
		samples = make([]laneHistory, len(edges))
	}
	histories := make([][]fifoTurn, len(net.roles))
	for b := range net.roles {
		var positions []int
		if c.proposed != nil {
			positions = slices.Clone(c.positions)
		}
		histories[b], err = postpone(ctx, cut.clone(), c.width, b, func(s fifoState, prefix []fifoTurn) {
			if positions != nil && len(prefix) != 0 {
				positions[prefix[len(prefix)-1].actor]++
			}
			unsafe := false
			for _, j := range incoming[b] {
				e, bounds := edges[j], &report.Routes[j]
				depth := len(s.queues[e])
				bounds.Minimum = max(bounds.Minimum, depth)
				sender := s.roles[e[0]]
				waiting := depth == bounds.Old && sender.node.Kind != "return" && sender.node.Action.Kind == "send" && sender.peers[0] == b
				bounds.Fixed = bounds.Fixed || waiting
				if c.monitor {
					samples[j].observe(depth, waiting, len(prefix)+1)
				}
				if report.Authorization != nil {
					next := report.Authorization.Slots[j]
					unsafe = unsafe || depth > next || waiting && next > bounds.Old
				}
			}
			if unsafe {
				lastBad[b] = append(lastBad[b][:0], positions...)
			}
		})
		if err != nil {
			return ResizeReport{}, "", err
		}
		if c.monitor {
			report.Monitor.fill(incoming[b], samples, c.positions, histories[b])
		}
	}
	if report.Authorization != nil {
		report.Authorization.Requirements = thresholds(lastBad, report.Authorization.Maximum)
	}
	return report, resizeCertificate(net, c, edges, report, ref.turns, histories), nil
}

// A report excludes an unsafe prefix when one role has advanced past it.
// Crossing a larger prefix excludes every prefix that it dominates.
func thresholds(lastBad [][]int, maximum []int) [][]ProgressThreshold {
	var largest [][]int
	for _, row := range lastBad {
		if row == nil || slices.ContainsFunc(largest, func(r []int) bool { return covers(r, row) }) {
			continue
		}
		largest = slices.DeleteFunc(largest, func(r []int) bool { return covers(row, r) })
		largest = append(largest, row)
	}
	clauses := make([][]ProgressThreshold, 0, len(largest))
	for _, row := range largest {
		clauses = append(clauses, releaseClause(row, maximum))
	}
	return clauses
}

func releaseClause(row, maximum []int) []ProgressThreshold {
	clause := []ProgressThreshold{}
	for role, limit := range maximum {
		if row[role] < limit {
			clause = append(clause, ProgressThreshold{role, row[role] + 1})
		}
	}
	return clause
}
