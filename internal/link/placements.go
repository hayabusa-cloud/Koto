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

type DirectedRoute struct {
	Sender    string `json:"sender"`
	Recipient string `json:"recipient"`
}

type Input struct {
	Name         string `json:"name"`
	Source       string `json:"source"`
	SourceSHA256 string `json:"source_sha256"`
}

type Requirement struct {
	Route int `json:"route"`
	Slots int `json:"slots"`
}

// PlacementReport lists the incomparable minimal allocations in route order.
// A feasible allocation meets a member of every clause in Requirements.
type PlacementReport struct {
	Format       string          `json:"format"`
	Participants []Input         `json:"participants"`
	Routes       []DirectedRoute `json:"routes"`
	Allocations  [][]int         `json:"minimal_allocations"`
	Requirements [][]Requirement `json:"requirements"`
	Schedules    [][]Turn        `json:"schedules,omitempty"`
	Proof        verify.Evidence `json:"proof"`
}

type queueLayout struct {
	edges []route
	index map[route]int
	upper []int
}

func layout(net network) queueLayout {
	var result queueLayout
	result.index = make(map[route]int)
	for actor, endpoint := range net.endpoints {
		for j, action := range endpoint.Program.Session {
			if !action.Send {
				continue
			}
			edge := route{actor, endpoint.peers[j]}
			i, ok := result.index[edge]
			if !ok {
				i = len(result.edges)
				result.index[edge] = i
				result.edges = append(result.edges, edge)
				result.upper = append(result.upper, 0)
			}
			result.upper[i]++
		}
	}
	return result
}

func (l queueLayout) run(net network, slots []int) fifoRun {
	return net.fifo(func(r route) int { return slots[l.index[r]] })
}

type failedPlacement struct {
	slots []int
	run   fifoRun
}

// Increase each capacity as far as possible while keeping a failing run.
// This is a search heuristic. The certificate checks the resulting cut directly.
func (l queueLayout) maximalFailure(ctx context.Context, net network, slots []int, run fifoRun) (failedPlacement, error) {
	bad := slices.Clone(slots)
	for i, limit := range l.upper {
		low, high := bad[i], limit
		for low < high {
			if err := ctx.Err(); err != nil {
				return failedPlacement{}, err
			}
			mid := low + (high-low+1)/2
			bad[i] = mid
			trial := l.run(net, bad)
			if trial.stalled != "" {
				low, run = mid, trial
			} else {
				high = mid - 1
			}
		}
		bad[i] = low
	}
	return failedPlacement{bad, run}, nil
}

func covers(a, b []int) bool {
	for i, width := range b {
		if a[i] < width {
			return false
		}
	}
	return true
}

func minimalInsert(plans [][]int, p []int) [][]int {
	for _, q := range plans {
		if covers(p, q) {
			return plans
		}
	}
	plans = slices.DeleteFunc(plans, func(q []int) bool { return covers(q, p) })
	return append(plans, p)
}

// Add a disjunction: retain a current model if it meets a literal, or grow
// exactly one required queue. Discard every candidate dominated by another.
func refinePlacements(ctx context.Context, plans [][]int, clause []Requirement) ([][]int, error) {
	next := make([][]int, 0)
	for _, p := range plans {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		if slices.ContainsFunc(clause, func(d Requirement) bool { return p[d.Route] >= d.Slots }) {
			next = minimalInsert(next, p)
			continue
		}
		for _, d := range clause {
			q := slices.Clone(p)
			q[d.Route] = d.Slots
			next = minimalInsert(next, q)
		}
	}
	return next, nil
}

// PreparePlacements derives allocations from typed endpoints. A checked run
// justifies each positive row. A reachable stopped room justifies each clause.
func PreparePlacements(ctx context.Context, path string) (PlacementReport, string, error) {
	net, err := load(path)
	if err != nil {
		return PlacementReport{}, "", err
	}
	return net.placements(ctx, nil)
}

func (net network) placements(ctx context.Context, recurring []*lang.Role) (PlacementReport, string, error) {
	l := layout(net)
	report := PlacementReport{
		Format: "koto/fifo-placements/1", Routes: make([]DirectedRoute, 0, len(l.edges)),
		Allocations: [][]int{make([]int, len(l.edges))}, Requirements: make([][]Requirement, 0),
	}
	for i, role := range net.roles {
		report.Participants = append(report.Participants, Input{role.Name, role.Source, net.endpoints[i].hash})
	}
	for _, e := range l.edges {
		report.Routes = append(report.Routes, DirectedRoute{net.roles[e[0]].Name, net.roles[e[1]].Name})
	}
	var failures []failedPlacement
search:
	for {
		successes := make([]fifoRun, 0, len(report.Allocations))
		for _, p := range report.Allocations {
			if err := ctx.Err(); err != nil {
				return PlacementReport{}, "", err
			}
			run := l.run(net, p)
			if run.stalled == "" {
				successes = append(successes, run)
				continue
			}
			bad, err := l.maximalFailure(ctx, net, p, run)
			if err != nil {
				return PlacementReport{}, "", err
			}
			clause := make([]Requirement, 0, len(bad.run.demands))
			for _, blocked := range bad.run.demands {
				i := l.index[blocked.edge]
				if blocked.slots <= bad.slots[i] || blocked.slots > l.upper[i] {
					return PlacementReport{}, "", fmt.Errorf("invalid blocked send at route %v, depth %d", blocked.edge, blocked.slots-1)
				}
				clause = append(clause, Requirement{i, blocked.slots})
			}
			next, err := refinePlacements(ctx, report.Allocations, clause)
			if err != nil {
				return PlacementReport{}, "", err
			}
			failures = append(failures, bad)
			report.Requirements = append(report.Requirements, clause)
			report.Allocations = next
			continue search
		}
		// An empty allocation frontier is itself a certified impossibility.
		if recurring != nil {
			report.Format = "koto/recurring-placements/1"
			for _, run := range successes {
				report.Schedules = append(report.Schedules, net.bitSchedule(run))
			}
		}
		return report, placementCertificate(net, l, report, successes, failures, recurring), nil
	}
}
