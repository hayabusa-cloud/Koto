// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package receipts_test

import (
	"context"
	"slices"
	"testing"

	"code.hybscloud.com/koto/internal/trace/receipts"
)

// For disjoint pairs, flattening every subset of reports would generate
// 2^40 remainders. Each pair needs only one row alongside the root.
func TestIndependentReports(t *testing.T) {
	const pairs = 40
	reports := make([][]uint32, pairs)
	for i := range uint32(pairs) {
		reports[i] = []uint32{2*i + 1, 2 * i}
	}
	l, err := receipts.Schedule(t.Context(), 2*pairs, reports, []receipts.Event{send(1), retire(0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	if len(l.Regions) != 1+pairs {
		t.Fatal("rows", len(l.Regions))
	}
	for r, mask := range reports {
		if len(l.Inputs[r][0]) != pairs-1 {
			t.Fatal("wrong number of pieces", r)
		}
		for _, j := range l.Inputs[r][0] {
			if len(l.Regions[j]) != 2 || slices.Contains(l.Regions[j], mask[0]) {
				t.Fatal("bad complement", r, j)
			}
		}
	}
}

func TestExtensionSeparatesPastOnly(t *testing.T) {
	// The new report joins two old components. A third, disjoint
	// report forces a row where both remain together.
	reports := [][]uint32{{0, 1}, {2, 3}, {4, 5}}
	old, err := receipts.Schedule(t.Context(), 6, reports, nil)
	if err != nil {
		t.Fatal(err)
	}
	u, err := receipts.Extend(t.Context(), old, reports, [][]uint32{{1, 2}})
	if err != nil {
		t.Fatal(err)
	}
	row := u.Inputs[2][0]
	if len(row) != 1 || !slices.Equal(u.Regions[row[0]], []uint32{0, 1, 2, 3}) {
		t.Fatal("new report must connect both pairs", row)
	}
	p := u.Parts[row[0]]
	if len(p) != 2 || !slices.Equal(p[0], reports[0]) || !slices.Equal(p[1], reports[1]) {
		t.Fatal("old pairs should be recovered separately", p)
	}
}

func TestRemovingBridge(t *testing.T) {
	reports := [][]uint32{{0, 1}, {1, 2}, {1}}
	l, err := receipts.Schedule(t.Context(), 3, reports, nil)
	if err != nil {
		t.Fatal(err)
	}
	ids := l.Inputs[2][0]
	if len(ids) != 2 || !slices.Equal(l.Regions[ids[0]], []uint32{0}) || !slices.Equal(l.Regions[ids[1]], []uint32{2}) {
		t.Fatal(l)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := receipts.Schedule(ctx, 3, reports, nil); err != context.Canceled {
		t.Fatal(err)
	}
}
