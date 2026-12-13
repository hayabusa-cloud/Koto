// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"math/bits"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/tempo"
)

type receiptTable struct {
	Groups []struct {
		Withdrawals, Publications []change
		Stride                    int
	}
	Labels          []int
	Alphabet        int
	SnapshotSources []change `json:"snapshot_sources,omitempty"`
	Followup        [][2]int `json:"followup,omitempty"`
}

type replySender struct {
	table receiptTable
	masks []uint64
}

func (tab receiptTable) sender(t *testing.T, need []change) replySender {
	t.Helper()
	var groups [][]change
	for _, g := range tab.Groups {
		groups = append(groups, g.Withdrawals)
	}
	return replySender{tab, withTable(t, need, groups).masks}
}

func (s replySender) key(w waiting) int {
	key := 0
	for i, mask := range s.masks {
		key += bits.OnesCount64(mask&^w.missing) * s.table.Groups[i].Stride
	}
	return key
}

func (s replySender) label(w waiting) byte {
	return byte(s.table.Labels[s.key(w)])
}

// The owner only tracks departures routed to its own room. Each bit of
// live stands for a key still possible on the fixed coordinates.
type replyView struct {
	facts    waiting
	atLeast  [][]uint64
	labels   []uint64
	live     uint64
	eligible uint64
	absent   []uint64
}

var _ tempo.Residual[replyView, change, uint64] = replyView{}

func (tab receiptTable) labelMasks(t *testing.T) []uint64 {
	t.Helper()
	if len(tab.Labels) > 64 {
		t.Fatal("the gallery uses a single word for possible keys")
	}
	masks := make([]uint64, tab.Alphabet)
	for key, label := range tab.Labels {
		masks[label] |= 1 << key
	}
	return masks
}

// thresholds(i)[k] selects the keys whose digit for group i is at least k.
// The last entry is empty so an inclusive upper bound needs no special case.
func (tab receiptTable) thresholds(i int) []uint64 {
	g := tab.Groups[i]
	base := len(g.Withdrawals) + 1
	keep := make([]uint64, base+1)
	for key := range tab.Labels {
		count := key / g.Stride % base
		for j := 0; j <= count; j++ {
			keep[j] |= 1 << key
		}
	}
	return keep
}

func (tab receiptTable) owner(t *testing.T, z change, need []change) replyView {
	t.Helper()
	r := replyView{labels: tab.labelMasks(t), live: ^(^uint64(0) << len(tab.Labels))}
	if len(tab.SnapshotSources) > 0 {
		r.absent = make([]uint64, len(tab.Labels))
	}
	var groups [][]change
	for i, g := range tab.Groups {
		if !slices.Contains(g.Publications, z) {
			continue
		}
		groups = append(groups, g.Withdrawals)
		if slices.Contains(tab.SnapshotSources, g.Withdrawals[0]) {
			if len(g.Withdrawals) != 1 {
				t.Fatal("a snapshot digit must identify one withdrawal")
			}
			bit := uint64(1) << slices.Index(need, g.Withdrawals[0])
			r.eligible |= bit
			for key := range tab.Labels {
				if key/g.Stride%2 == 0 {
					r.absent[key] |= bit
				}
			}
			r.atLeast = append(r.atLeast, nil)
			continue
		}
		r.atLeast = append(r.atLeast, tab.thresholds(i))
	}
	r.facts = withTable(t, need, groups)
	return r
}

func (r replyView) Step(e change) replyView {
	old := r.facts.missing
	r.facts = r.facts.Step(e)
	if changed := (old ^ r.facts.missing) &^ r.eligible; changed != 0 {
		for i, mask := range r.facts.masks {
			if changed&mask != 0 {
				seen := bits.OnesCount64(mask &^ r.facts.missing)
				r.live &= r.atLeast[i][seen]
				break
			}
		}
	}
	return r
}

func (r replyView) Observe() uint64 { return r.live }

func (r replyView) accepts(label byte) bool {
	need, ok := r.repair(label)
	return ok && need == 0
}

// Every surviving key gives the same local report on the eligible
// digits. A zero mask succeeds immediately. No key means wait for a new reply.
func (r replyView) repair(label byte) (uint64, bool) {
	if int(label) >= len(r.labels) {
		return 0, false
	}
	keys := r.Observe() & r.labels[label]
	if keys == 0 || r.eligible == 0 {
		return 0, keys != 0
	}
	return r.absent[bits.TrailingZeros64(keys)] &^ r.facts.missing, true
}

func TestDerivedReceipts(t *testing.T) {
	for _, tc := range []struct {
		name         string
		keys, labels int
	}{
		{"shared", 24, 16},
		{"irregular", 32, 26},
		{"iris", 32, 24},
		{"lily", 24, 20},
		{"all", 32, 32},
		{"partial", 12, 10},
		{"shared-paired", 32, 20},
		{"lily-paired", 32, 22},
	} {
		t.Run(tc.name, func(t *testing.T) {
			d := readJSON[decision](t, tc.name+"-rollout.json", "")
			log := readJSON[rollout](t, strings.TrimSuffix(tc.name, "-paired")+"-plans.json", d.Applied.Log)
			b := readJSON[batch](t, "shared.json", d.Digest).Handoff
			tab := d.Applied.Rollout.Receipts
			if len(tab.Labels) != tc.keys || tab.Alphabet != tc.labels ||
				!slices.Equal(tab.SnapshotSources, log.SnapshotSources) {
				t.Fatalf("got %d keys and %d labels", len(tab.Labels), tab.Alphabet)
			}
			sender := tab.sender(t, b[:5])
			var sent [32]int
			var reports [32]waiting
			for a := range reports {
				w := withTable(t, b[:5], nil)
				for i, e := range w.need {
					if a&(1<<i) != 0 {
						w = w.Step(e).Step(e)
					}
				}
				reports[a] = w
				sent[a] = int(sender.label(w))
			}
			saveLog(t, tc.name+"-derived.json", sent)
			if strings.HasSuffix(tc.name, "-paired") {
				var retained [32]bool
				for a, report := range reports {
					label, bit := sender.encode(report)
					if int(label) != sent[a] || sender.recover(label, bit) != uint64(a) {
						t.Fatalf("lost report %05b after a follow-up", a)
					}
					retained[a] = bit
				}
				saveLog(t, tc.name+"-bits.json", retained)
			}
			checks, cuts := 0, 0
			for _, z := range b[5:] {
				room := publisher(t, d.Applied.Rollout.Routes, log, z)
				start := tab.owner(t, z, room.need)
				eligible := room
				for _, e := range log.SnapshotSources {
					eligible = eligible.Step(e)
				}
				var views [32]replyView
				var plans [32]waiting
				for v := range views {
					r, p := start, room
					for i, e := range b[:5] {
						if v&(1<<i) != 0 {
							r, p = r.Step(e).Step(e), p.Step(e)
						}
					}
					views[v], plans[v] = r, p
				}
				for v, owner := range views {
					var possible uint64
					for a, replica := range plans {
						// Future reports may omit any eligible departure.
						missing := replica.missing &^ plans[v].missing
						if missing&eligible.missing == 0 {
							possible |= 1 << sent[a]
						}
						if plans[v].missing&^replica.missing != 0 {
							continue
						}
						checks++
						gap, ok := owner.repair(byte(sent[a]))
						if ok != (missing&eligible.missing == 0) || ok && gap != missing {
							t.Fatalf("%s: copied %05b, visible %05b, gap %05b, possible %t", z.ID, a, v, gap, ok)
						}
						// Each subset can come first in some order of the
						// visible withdrawals. Replay the actual plans.
						credit := room.missing &^ eligible.missing &^ plans[v].missing
						for cut := credit; ; cut = (cut - 1) & credit {
							cuts++
							merged := replica.merge(^cut)
							same := true
							for i := range log.Plans {
								same = same && merged.permits(i) == plans[v].permits(i)
							}
							if (ok && gap&^cut == 0) != same {
								t.Fatalf("%s: copied %05b, visible %05b, snapshot %05b", z.ID, a, v, cut)
							}
							if cut == 0 {
								break
							}
						}
					}
					for label, keys := range owner.labels {
						if (owner.Observe()&keys != 0) != (possible&(1<<label) != 0) {
							t.Fatalf("%s: wrong expiration at %05b for label %d", z.ID, v, label)
						}
					}
				}
				if _, ok := start.repair(byte(tab.Alphabet)); ok {
					t.Fatal("unknown label accepted")
				}
				if n := testing.AllocsPerRun(1000, func() {
					if !start.Step(b[0]).accepts(sender.label(reports[1])) {
						t.Fatal("current reply rejected")
					}
				}); n != 0 {
					t.Fatalf("send, step and check allocated %g objects", n)
				}
			}
			t.Logf("%d keys, %d labels, %d delayed comparisons, %d snapshot choices, zero allocations per send, step and check", tc.keys, tc.labels, checks, cuts)
		})
	}
}
