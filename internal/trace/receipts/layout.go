// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package receipts

import (
	"context"
	"fmt"
	"slices"
)

// Layout is a candidate for Lean to check. Row zero covers the whole catalog.
// Inputs[r][j] lists the old rows needed alongside row j for report r.
type Layout struct {
	Regions [][]uint32
	Inputs  [][][]int
}

// Schedule closes the root under removing each declared report. A remainder
// splits wherever no report can draw on two pieces. Split inside the remaining
// region, since removing a bridge can disconnect a previously connected group.
func Schedule(ctx context.Context, size int, reports [][]uint32, events []Event) (Layout, error) {
	incident := make([][]int, size)
	declared := make(map[string]bool)
	for r, mask := range reports {
		if len(mask) == 0 {
			return Layout{}, fmt.Errorf("report %d has no candidate messages", r)
		}
		for _, i := range mask {
			if uint(i) >= uint(size) {
				return Layout{}, fmt.Errorf("report %d includes unknown message %d", r, i)
			}
			incident[i] = append(incident[i], r)
		}
		declared[maskKey(mask)] = true
	}
	for i, e := range events {
		if e.Send == nil && !declared[maskKey(e.Retire)] {
			return Layout{}, fmt.Errorf("retirement at event %d is missing from reports", i)
		}
	}
	all := make([]uint32, size)
	for i := range all {
		all[i] = uint32(i)
	}
	l := Layout{Regions: [][]uint32{all}, Inputs: make([][][]int, len(reports))}
	slots := map[string]int{fmt.Sprint(all): 0}
	for j := 0; j < len(l.Regions); j++ {
		if err := ctx.Err(); err != nil {
			return Layout{}, err
		}
		for r, mask := range reports {
			row := l.Regions[j]
			inputs := []int{j}
			if rest, changed := components(row, mask, reports, incident); changed {
				inputs = nil
				for _, part := range rest {
					key := fmt.Sprint(part)
					id, seen := slots[key]
					if !seen {
						id = len(l.Regions)
						slots[key] = id
						l.Regions = append(l.Regions, part)
					}
					inputs = append(inputs, id)
				}
			}
			l.Inputs[r] = append(l.Inputs[r], inputs)
		}
	}
	return l, nil
}

// Extension preserves the numbering of existing reports. Parts decomposes
// each new row into pieces that were independent under the original menu.
type Extension struct {
	Layout
	Reports [][]uint32
	Parts   [][][]uint32
}

// Extend takes a validated schedule and its original reports. Only the
// original menu could have introduced dependencies in the past.
func Extend(ctx context.Context, old Layout, reports, additional [][]uint32) (Extension, error) {
	size := len(old.Regions[0])
	all := slices.Concat(reports, additional)
	next, err := Schedule(ctx, size, all, nil)
	if err != nil {
		return Extension{}, err
	}
	incident := make([][]int, size)
	for r, mask := range reports {
		for _, i := range mask {
			incident[i] = append(incident[i], r)
		}
	}
	stored := make(map[string]bool, len(old.Regions))
	for _, row := range old.Regions {
		stored[fmt.Sprint(row)] = true
	}
	parts := make([][][]uint32, len(next.Regions))
	for j, row := range next.Regions {
		if err := ctx.Err(); err != nil {
			return Extension{}, err
		}
		if stored[fmt.Sprint(row)] {
			parts[j] = [][]uint32{row}
		} else {
			parts[j], _ = components(row, nil, reports, incident)
		}
	}
	return Extension{next, all, parts}, nil
}

func maskKey(mask []uint32) string {
	xs := slices.Clone(mask)
	slices.Sort(xs)
	return fmt.Sprint(slices.Compact(xs))
}

func components(row, remove []uint32, reports [][]uint32, incident [][]int) ([][]uint32, bool) {
	unseen := make(map[uint32]bool, len(row))
	for _, x := range row {
		unseen[x] = true
	}
	for _, x := range remove {
		delete(unseen, x)
	}
	if remove != nil && len(unseen) == len(row) {
		return nil, false
	}
	expanded := make(map[int]bool)
	var parts [][]uint32
	for _, x := range row {
		if !unseen[x] {
			continue
		}
		part := []uint32{x}
		delete(unseen, x)
		for j := 0; j < len(part); j++ {
			for _, r := range incident[part[j]] {
				if expanded[r] {
					continue
				}
				expanded[r] = true
				for _, y := range reports[r] {
					if unseen[y] {
						delete(unseen, y)
						part = append(part, y)
					}
				}
			}
		}
		slices.Sort(part)
		parts = append(parts, part)
	}
	return parts, true
}
