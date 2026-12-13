// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"context"
	"errors"
	"fmt"
	"math"
	"math/bits"
	"testing"
)

// Enumerate actual reports and containing cuts. An owner at the same cut
// must distinguish a current report from one missing an incident event.
// This oracle knows nothing about groups, keys or digit comparisons.
func receiptProblem(n int, rows []int, eligible int) ([]NoticeRoute, []uint64) {
	routes := make([]NoticeRoute, n)
	for i := range routes {
		routes[i].Withdrawal = discoveryEvent{Op: "leave", ID: fmt.Sprint(i), Generation: 1}
		for j, mask := range rows {
			if mask&(1<<i) != 0 {
				z := discoveryEvent{Op: "join", ID: fmt.Sprint(n + j), Generation: 1, Kind: "room"}
				routes[i].Publications = append(routes[i].Publications, z)
			}
		}
	}
	edges := make([]uint64, 1<<n)
	for v := range edges {
		for cut := range edges {
			if cut&^(eligible&v) != 0 {
				continue
			}
			for _, row := range rows {
				var current, stale uint64
				for a := range edges {
					if a&^v == 0 {
						if (a|cut)&row == v&row {
							current |= 1 << a
						} else {
							stale |= 1 << a
						}
					}
				}
				for a := range edges {
					if current&(1<<a) != 0 {
						edges[a] |= stale
					} else if stale&(1<<a) != 0 {
						edges[a] |= current
					}
				}
			}
		}
	}
	return routes, edges
}

// Price a partition of all eight reports by taking one independent
// subset at a time. Each subproblem has a smaller bit mask.
func smallPrice(edges []uint64, capacity int) int {
	var cost [256]int
	for set := 1; set < len(cost); set++ {
		cost[set] = len(edges)
	next:
		for group := set; group != 0; group = (group - 1) & set {
			if bits.OnesCount(uint(group)) > capacity {
				continue
			}
			for v, row := range edges {
				if group&(1<<v) != 0 && uint64(group)&row != 0 {
					continue next
				}
			}
			cost[set] = min(cost[set], 1+cost[set^group])
		}
	}
	return cost[255]
}

func TestReceiptPrice(t *testing.T) {
	for a := 1; a < 8; a++ {
		for b := 1; b < 8; b++ {
			for c := 1; c < 8; c++ {
				var rows [3]int
				for i, audience := range []int{a, b, c} {
					for j := range rows {
						rows[j] |= (audience >> j & 1) << i
					}
				}
				for allowed := range 8 {
					routes, edges := receiptProblem(3, rows[:], allowed)
					var sources []discoveryEvent
					for i, route := range routes {
						if allowed&(1<<i) != 0 {
							sources = append(sources, route.Withdrawal)
						}
					}
					tab, err := deriveReceipts(t.Context(), routes, sources, ReceiptOptions{Limit: 8})
					if err != nil {
						t.Fatal(err)
					}
					if want := smallPrice(edges, len(edges)); tab.Alphabet != want {
						t.Fatalf("rows %03b, sources %03b: got %d labels, want %d", rows, allowed, tab.Alphabet, want)
					}
					checkPairs(t, routes, sources, edges)
				}
			}
		}
	}
}

func checkPairs(t *testing.T, routes []NoticeRoute, sources []discoveryEvent, edges []uint64) {
	t.Helper()
	tab, err := deriveReceipts(t.Context(), routes, sources, ReceiptOptions{Limit: len(edges), Followup: true})
	if err != nil {
		t.Fatal(err)
	}
	// A label and one bit have room for at most two distinct reports.
	want := smallPrice(edges, 2)
	if tab.Alphabet != want || len(tab.Followup) != want || len(tab.Labels) != len(edges) {
		t.Fatalf("got %+v, want %d labels for %d reports", tab, want, len(edges))
	}
	for a, label := range tab.Labels {
		// The union of all changes that could share this reply
		// must itself give a compatible report.
		var change int
		for b := range edges {
			if edges[a]&(1<<b) == 0 {
				change |= a ^ b
			}
		}
		b := a ^ change
		if edges[a]&(1<<b) != 0 || tab.Labels[b] != label ||
			tab.Followup[label] != [2]int{min(a, b), max(a, b)} {
			t.Fatalf("report %03b, change %03b, edges %08b: %+v", a, change, edges[a], tab)
		}
	}
}

func TestReceiptCliqueGap(t *testing.T) {
	routes, edges := receiptProblem(5, []int{31, 3, 13, 22}, 0)
	var clique int
	var extend func(uint64, int)
	extend = func(rest uint64, size int) {
		clique = max(clique, size)
		for size+bits.OnesCount64(rest) > clique {
			v := bits.TrailingZeros64(rest)
			rest &= rest - 1
			extend(rest&edges[v], size+1)
		}
	}
	extend(1<<len(edges)-1, 0)
	tab, err := deriveReceipts(t.Context(), routes, nil, ReceiptOptions{Limit: 32})
	if err != nil {
		t.Fatal(err)
	}
	if clique != 25 || tab.Alphabet != 26 || len(tab.probes) <= tab.Alphabet {
		t.Fatalf("clique %d, alphabet %d, probes %d", clique, tab.Alphabet, len(tab.probes))
	}
}

func TestReceiptLimits(t *testing.T) {
	routes, _ := receiptProblem(5, []int{31, 15, 23, 27}, 0)
	if _, err := deriveReceipts(t.Context(), routes, nil, ReceiptOptions{Limit: 23}); err == nil {
		t.Fatal("a grouped key was silently omitted")
	}
	tab, err := deriveReceipts(t.Context(), routes, nil, ReceiptOptions{Limit: 24})
	if err != nil || len(tab.Labels) != 24 || tab.Alphabet != 16 {
		t.Fatalf("expected 24 keys and 16 labels: %+v, %v", tab, err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := deriveReceipts(ctx, routes, nil, ReceiptOptions{Limit: 24}); !errors.Is(err, context.Canceled) {
		t.Fatalf("cancelled request: %v", err)
	}
	// Each source doubles the width. Reject before the product wraps.
	routes = make([]NoticeRoute, bits.UintSize)
	for i := range routes {
		routes[i].Withdrawal = discoveryEvent{Op: "leave", ID: fmt.Sprint(i), Generation: 1}
		routes[i].Publications = []discoveryEvent{{Op: "join", ID: fmt.Sprint(i + len(routes)), Generation: 1}}
	}
	if _, err := deriveReceipts(t.Context(), routes, nil, ReceiptOptions{Limit: math.MaxInt}); err == nil {
		t.Fatal("the key count overflowed")
	}
}
