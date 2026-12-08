// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import "slices"

// The worker chooses the width questions before the desks start reporting.
// Symbol zero means that no threshold has been reached. Each later symbol
// names the next distinct threshold for that desk.
type reportAlphabet [desks][]int

func alphabet(questions []clause) reportAlphabet {
	var levels reportAlphabet
	for _, c := range questions {
		var first [desks]int
		for _, t := range c {
			if first[t.Role] == 0 || t.Position < first[t.Role] {
				first[t.Role] = t.Position
			}
		}
		for i, k := range first {
			if k != 0 {
				levels[i] = append(levels[i], k)
			}
		}
	}
	for i := range levels {
		slices.Sort(levels[i])
		levels[i] = slices.Compact(levels[i])
	}
	return levels
}

func (a *reportAlphabet) symbol(desk, count int) int {
	k, hit := slices.BinarySearch(a[desk], count)
	if hit {
		k++
	}
	return k
}

type deskNotice struct{ desk, symbol int }

func (a *reportAlphabet) deliver(lower *[desks]int, notice deskNotice) {
	if notice.symbol > 0 {
		floor := a[notice.desk][notice.symbol-1]
		lower[notice.desk] = max(lower[notice.desk], floor)
	}
}

func (cut *liveCut) subscriptions() (allWidths, oneSlot reportAlphabet) {
	var all, one []clause
	for i, route := range cut.outgoing {
		m := cut.monitor.Routes[i]
		all = append(all, m.Depths...)
		all = append(all, m.Growth)
		one = append(one, m.requirement(route.Old, 1))
	}
	return alphabet(all), alphabet(one)
}
