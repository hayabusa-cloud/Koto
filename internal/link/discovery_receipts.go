// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"context"
	"fmt"
	"slices"
)

// ReceiptOptions bounds the number of report keys. Followup keeps a
// separate digit for each withdrawal so one later bit can recover the key.
type ReceiptOptions struct {
	Limit    int
	Followup bool
}

// ReceiptTable encodes one report before the publication is selected.
// When present, Followup[label] holds the keys for false and true.
type ReceiptTable struct {
	Groups          []ReceiptGroup   `json:"groups"`
	Labels          []int            `json:"labels"`
	Alphabet        int              `json:"alphabet"`
	SnapshotSources []discoveryEvent `json:"snapshot_sources,omitempty"`
	Followup        [][2]int         `json:"followup,omitempty"`

	probes []int
}

// ReceiptGroup contributes stride times the number of distinct reported
// withdrawals in this group to the index into Labels.
type ReceiptGroup struct {
	Withdrawals  []discoveryEvent `json:"withdrawals"`
	Publications []discoveryEvent `json:"publications"`
	Stride       int              `json:"stride"`

	snapshot bool
}

func (g ReceiptGroup) digit(i int) int {
	return i / g.Stride % (len(g.Withdrawals) + 1)
}

func deriveReceipts(ctx context.Context, routes []NoticeRoute, sources []discoveryEvent, options ReceiptOptions) (*ReceiptTable, error) {
	eligible := make(map[discoveryEvent]bool, len(sources))
	for _, e := range sources {
		if eligible[e] {
			return nil, fmt.Errorf("snapshot_sources repeats %s generation %d", e.ID, e.Generation)
		}
		eligible[e] = true
	}
	// A snapshot may supply just one of two events with the same
	// audience. Only fixed events can share a counter.
	groups := make([]ReceiptGroup, 0)
	for _, r := range routes {
		if options.Followup || eligible[r.Withdrawal] {
			groups = append(groups, ReceiptGroup{Withdrawals: []discoveryEvent{r.Withdrawal},
				Publications: r.Publications, snapshot: eligible[r.Withdrawal]})
			delete(eligible, r.Withdrawal)
			continue
		}
		i := slices.IndexFunc(groups, func(g ReceiptGroup) bool {
			return !g.snapshot && slices.Equal(g.Publications, r.Publications)
		})
		if i < 0 {
			i = len(groups)
			groups = append(groups, ReceiptGroup{Publications: r.Publications})
		}
		groups[i].Withdrawals = append(groups[i].Withdrawals, r.Withdrawal)
	}

	for _, e := range sources {
		if eligible[e] {
			return nil, fmt.Errorf("snapshot_sources requires a pending routed withdrawal for %s generation %d", e.ID, e.Generation)
		}
	}
	width := 1
	rows := make(map[discoveryEvent][]ReceiptGroup)
	for i := range groups {
		base := len(groups[i].Withdrawals) + 1
		if width > options.Limit/base {
			return nil, fmt.Errorf("receipt table exceeds -receipts limit of %d grouped keys", options.Limit)
		}
		groups[i].Stride = width
		width *= base
		if options.Followup {
			continue
		}
		for _, z := range groups[i].Publications {
			rows[z] = append(rows[z], groups[i])
		}
	}

	table := &ReceiptTable{Groups: groups, SnapshotSources: sources}
	if options.Followup {
		if err := table.pair(ctx, width); err != nil {
			return nil, err
		}
		return table, nil
	}

	// Grow with completed rows so even a very large limit leaves time
	// for cancellation before allocating the full graph.
	var adj [][]int
	for i := range width {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		adj = append(adj, nil)
		for j := range i {
			for _, row := range rows {
				if distinguish(row, i, j) {
					adj[i] = append(adj[i], j)
					adj[j] = append(adj[j], i)
					break
				}
			}
		}
	}
	if err := table.color(ctx, adj); err != nil {
		return nil, err
	}
	return table, nil
}

// A snapshot can remove every eligible difference in one direction.
// Only opposing fixed differences prevent it from exposing a mismatch.
func distinguish(row []ReceiptGroup, i, j int) bool {
	var less, more, different bool
	for _, g := range row {
		x, y := g.digit(i), g.digit(j)
		different = different || x != y
		if !g.snapshot {
			less = less || x < y
			more = more || x > y
		}
	}
	return different && !(less && more)
}

// Prefer the key with the most forbidden labels, breaking ties by the
// number of unassigned neighbors and then by the key's index.
func nextKey(adj [][]int, labels []int, seen []bool) int {
	pick, saturation, degree := -1, -1, -1
	for v, neighbors := range adj {
		if labels[v] >= 0 {
			continue
		}
		clear(seen)
		distinct, free := 0, 0
		for _, w := range neighbors {
			if c := labels[w]; c < 0 {
				free++
			} else if !seen[c] {
				seen[c] = true
				distinct++
			}
		}
		if distinct > saturation || distinct == saturation && free > degree {
			pick, saturation, degree = v, distinct, free
		}
	}
	return pick
}

func (t *ReceiptTable) color(ctx context.Context, adj [][]int) error {
	t.Alphabet = len(adj)
	t.Labels = make([]int, len(adj))
	labels := make([]int, len(adj))
	for i := range adj {
		t.Labels[i], labels[i] = i, -1
	}
	seen := make([]bool, len(adj))
	var visit func(left, used int) error
	visit = func(left, used int) error {
		if err := ctx.Err(); err != nil {
			return err
		}
		if used >= t.Alphabet {
			return nil
		}
		if left == 0 {
			t.Alphabet = used
			copy(t.Labels, labels)
			return nil
		}

		v := nextKey(adj, labels, seen)
		if t.probes != nil {
			t.probes = append(t.probes, v)
		}
		// ReplyBound.probe visits reusable classes newest first.
		for c := used - 1; c >= 0; c-- {
			if slices.ContainsFunc(adj[v], func(w int) bool { return labels[w] == c }) {
				continue
			}
			labels[v] = c
			if err := visit(left-1, used); err != nil {
				return err
			}
		}
		if used+1 < t.Alphabet {
			labels[v] = used
			if err := visit(left-1, used+1); err != nil {
				return err
			}
		}
		labels[v] = -1
		return nil
	}
	if err := visit(len(adj), 0); err != nil {
		return err
	}
	// Replay with the final strict bound. Record just the chosen keys,
	// omitting discarded searches under larger bounds.
	t.probes = make([]int, 0, len(adj))
	return visit(len(adj), 0)
}

// A bit in a row denotes one withdrawal in the report. Fixed
// withdrawals cannot be supplied by an eligible snapshot.
type answerRow struct {
	all, fixed int
}

// A room touched by a change must see both a loss and a gain on
// its fixed withdrawals. Remove an unsupported row and repeat until
// every remaining change can be made at once.
func partner(rows []answerRow, domain, report int) int {
	keep := domain
	for {
		before := keep
		for _, row := range rows {
			free := row.fixed & keep
			if free&report == 0 || free&^report == 0 {
				keep &^= row.all
			}
		}
		if keep == before {
			return report ^ keep
		}
	}
}

// Every nontrivial pair has the same reversible changes at both
// ends. The larger key can look up the smaller key's label directly.
func (t *ReceiptTable) pair(ctx context.Context, width int) error {
	var rows []answerRow
	index := make(map[discoveryEvent]int)
	for _, g := range t.Groups {
		for _, z := range g.Publications {
			i, ok := index[z]
			if !ok {
				i = len(rows)
				index[z] = i
				rows = append(rows, answerRow{})
			}
			rows[i].all |= g.Stride
			if !g.snapshot {
				rows[i].fixed |= g.Stride
			}
		}
	}
	for i := range width {
		if err := ctx.Err(); err != nil {
			return err
		}
		j := partner(rows, width-1, i)
		if j < i {
			t.Labels = append(t.Labels, t.Labels[j])
			continue
		}
		t.Labels = append(t.Labels, len(t.Followup))
		t.Followup = append(t.Followup, [2]int{i, j})
	}
	t.Alphabet = len(t.Followup)
	return nil
}
