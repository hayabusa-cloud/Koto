// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import "slices"

// A monitor uses the participant and route order of its enclosing report.
type CapacityMonitor struct {
	Maximum []int          `json:"maximum_positions"`
	Routes  []RouteMonitor `json:"routes"`
}

// Depths[k] records the last cut that ruled out k slots. Growth records
// the last cut where an additional slot would enable a waiting sender.
// A null entry is clear. A present clause clears when any threshold is met.
type RouteMonitor struct {
	Depths [][]ProgressThreshold `json:"depth_requirements"`
	Growth []ProgressThreshold   `json:"growth_requirement"`
}

// Indices are one-based so zero can denote an event that never occurred.
type laneHistory struct {
	atDepth []int
	waiting int
}

func (h *laneHistory) observe(depth int, waiting bool, index int) {
	if depth > len(h.atDepth) {
		h.atDepth = append(h.atDepth, make([]int, depth-len(h.atDepth))...)
	}
	if depth > 0 {
		h.atDepth[depth-1] = index
	}
	if waiting {
		h.waiting = index
	}
}

// For width k, take the latest cut of any depth greater than k. Several
// incoming lanes can share a cut. Materialize its report clause just once.
func (m *CapacityMonitor) fill(incoming []int, history []laneHistory, base []int, turns []fifoTurn) {
	clauses := make(map[int][]ProgressThreshold)
	for _, j := range incoming {
		h := &history[j]
		last := 0
		for k := len(h.atDepth) - 1; k >= 0; k-- {
			last = max(last, h.atDepth[k])
			h.atDepth[k] = last
			clauses[last] = nil
		}
		if h.waiting != 0 {
			clauses[h.waiting] = nil
		}
	}
	positions := slices.Clone(base)
	for i := 0; i <= len(turns); i++ {
		if i > 0 {
			positions[turns[i-1].actor]++
		}
		if _, needed := clauses[i+1]; needed {
			clauses[i+1] = releaseClause(positions, m.Maximum)
		}
	}
	for _, j := range incoming {
		h := history[j]
		row := RouteMonitor{Depths: make([][]ProgressThreshold, len(h.atDepth)), Growth: clauses[h.waiting]}
		for k, cut := range h.atDepth {
			row.Depths[k] = clauses[cut]
		}
		m.Routes[j] = row
	}
}
