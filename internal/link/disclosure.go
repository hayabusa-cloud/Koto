// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	_ "embed"
	"fmt"
	"slices"
	"strings"
)

//go:embed disclosure.lean.txt
var disclosureLaws string

// A sender's relevant action enqueues the last requested entry, counting
// the entries that this receiver has already consumed along the same route.
func writeDisclosureRuns(b *strings.Builder, net network, c cutSpec, focus int, counts []int, reference []fifoTurn) {
	writeTurns(b, "heldRun", net.startFIFO().runWithin(c.width, map[int]int{focus: c.positions[focus]}))
	outstanding := slices.Clone(counts)
	received := 0
	for _, e := range reference {
		if received == c.positions[focus] {
			break
		}
		if e.actor == focus {
			received++
			if e.operation == "receive" && counts[e.peer] > 0 {
				outstanding[e.peer]++
			}
		}
	}
	positions := make([]int, len(counts))
	histories := make([]string, len(counts))
	for i := range histories {
		histories[i] = "[]"
	}
	for _, e := range reference {
		positions[e.actor]++
		if e.operation != "send" || e.peer != focus || outstanding[e.actor] == 0 {
			continue
		}
		outstanding[e.actor]--
		if outstanding[e.actor] == 0 {
			// No other participant has a limit. The last cut below the
			// sender's threshold gives all reports compatible with its absence.
			left := map[int]int{focus: c.positions[focus], e.actor: positions[e.actor] - 1}
			word := net.startFIFO().runWithin(c.width, left)
			name := fmt.Sprintf("missing%d", e.actor)
			writeTurns(b, name, word)
			histories[e.actor] = name
		}
	}
	fmt.Fprintf(b, "def missingRuns : List (List Turn) := [%s]\n", strings.Join(histories, ","))
}
