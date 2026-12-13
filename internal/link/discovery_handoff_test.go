// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"math/bits"
	"slices"
	"testing"
)

// Compare the two cuts to every wait relation between two withdrawals
// and two publications. Decide ambiguity by assigning provider positions
// on each actual roster, without probes, paths or flow.
func TestHandoffAgainstOrders(t *testing.T) {
	var batches, orders, conflicts, refused int
	for mask := range 1 << 12 {
		p := discoveryPolicy{Request: "root", Accepts: []string{"a"}}
		if mask&1 != 0 {
			p.Accepts = append(p.Accepts, "b")
		}
		for i, name := range []string{"a", "b", "c", "d"} {
			k := offerKind{Name: name, Leave: "retire"}
			for j, to := range [4][2]string{{"b", "c"}, {"d", "c"}, {"home", "b"}, {"home", "a"}}[i] {
				if mask&(2<<(2*i+j)) != 0 {
					k.Accepts = append(k.Accepts, to)
				}
			}
			if i == 1 && mask&512 != 0 || i == 3 && mask&1024 != 0 {
				k.Leave = "spare"
			}
			p.Kinds = append(p.Kinds, k)
		}
		p.Events = []discoveryEvent{{"join", "1", 1, "a"}, {"join", "2", 1, "b"}}
		p.Handoff = []discoveryEvent{{"leave", "1", 1, ""}, {"leave", "2", 1, ""}, {"join", "3", 1, "c"}, {"join", "4", 1, "d"}}
		if mask&512 != 0 {
			p.Events = append(p.Events, discoveryEvent{"leave", "2", 1, ""})
			p.Handoff[1].Op = "retire"
		}
		if mask&1024 != 0 {
			p.Events = append(p.Events, p.Handoff[3])
			p.Handoff[3] = discoveryEvent{"leave", "4", 1, ""}
		}
		if mask&2048 != 0 {
			p.Events = append(p.Events, discoveryEvent{"join", "5", 1, "a"})
		}
		kinds, err := p.index("home")
		if err != nil {
			t.Fatal(err)
		}
		book, err := p.replay(kinds)
		if err != nil {
			t.Fatal(err)
		}
		var bad [16]bool
		var books [16][]Offer
		for done := range bad {
			q := p
			q.Events = slices.Clone(p.Events)
			for i, e := range p.Handoff {
				if done&(1<<i) != 0 {
					q.Events = append(q.Events, e)
				}
			}
			actual, err := q.replay(kinds)
			if err != nil {
				t.Fatal(err)
			}
			books[done] = actual
			bad[done] = alternateExists(p, kinds, roster(actual))
		}
		if bad[0] {
			continue
		}
		h, err := p.handoff("home", kinds, book)
		if bad[15] {
			if err == nil {
				t.Fatalf("menu %d accepted an ambiguous final roster", mask)
			}
			refused++
			continue
		}
		if err != nil {
			t.Fatalf("menu %d: %v", mask, err)
		}
		batches++
		if bad[12] {
			conflicts++
		}
		// Compare a single replay to all supersets, including departures
		// that create spares. A finished event stays in the same incarnation.
		for done, current := range books {
			var log []discoveryEvent
			for i, e := range p.Handoff {
				if done&(1<<i) != 0 {
					log = append(log, e)
				}
			}
			free := true
			for later, ambiguous := range bad {
				if later&done == done && ambiguous {
					free = false
					break
				}
			}
			peak := h.publicationsFirst(current, log)
			if p.decide("home", kinds, roster(peak), false).Forced != free {
				t.Fatalf("menu %d after %04b: expected all orders safe = %t", mask, done, free)
			}
			// The last two proposals publish. Compare the full move-to-front
			// book, including the position of every previous tombstone.
			q := p
			q.Events = slices.Concat(p.Events, log)
			for i := 2; i < 4; i++ {
				if done&(1<<i) == 0 {
					q.Events = append(q.Events, p.Handoff[i])
				}
			}
			want, err := q.replay(kinds)
			if err != nil || !slices.Equal(peak, want) {
				t.Fatalf("menu %d after %04b: got %v, want %v (%v)", mask, done, peak, want, err)
			}
		}
		for wait := range 16 {
			orders++
			chosen := true
			safe := true
			var drop, hold int
			for done, ambiguous := range bad {
				allowed := true
				for i := range 2 {
					for j := range 2 {
						edge := wait&(1<<(i*2+j)) != 0
						selected := slices.Contains(h.WaitFor, p.Handoff[i]) && slices.Contains(h.Hold, p.Handoff[j+2])
						chosen = chosen && edge == selected
						if edge {
							drop |= 1 << i
							hold |= 1 << j
							if done&(1<<i) == 0 && done&(4<<j) != 0 {
								allowed = false
							}
						}
					}
				}
				if allowed && ambiguous {
					safe = false
				}
			}
			if chosen && !safe || safe && (bits.OnesCount(uint(drop)) < len(h.WaitFor) || bits.OnesCount(uint(hold)) < len(h.Hold)) {
				t.Fatalf("menu %d, waits %04b, safe=%t, plan %+v", mask, wait, safe, h)
			}
		}
	}
	if conflicts == 0 || refused == 0 {
		t.Fatal("no conflicting examples")
	}
	t.Logf("%d safe batches, %d with unsafe interleavings, %d orders, %d ambiguous destinations", batches, conflicts, orders, refused)
}

func TestHandoffRerouting(t *testing.T) {
	// The first path uses a,c. Reaching a second unit requires changing
	// this to a,d so that b can use c.
	p := discoveryPolicy{Request: "root", Accepts: []string{"a", "b"},
		Kinds: []offerKind{
			{"a", []string{"c", "d"}, "retire"}, {"b", []string{"c"}, "retire"},
			{"c", []string{"x"}, "retire"}, {"d", []string{"x"}, "retire"},
			{"x", []string{"home"}, "retire"},
		}}
	for _, name := range []string{"a", "b", "c", "d"} {
		p.Events = append(p.Events, discoveryEvent{"join", name, 1, name})
		p.Handoff = append(p.Handoff, discoveryEvent{"leave", name, 1, ""})
	}
	p.Handoff = append(p.Handoff, discoveryEvent{"join", "x", 1, "x"})
	kinds, err := p.index("home")
	if err != nil {
		t.Fatal(err)
	}
	book, err := p.replay(kinds)
	if err != nil {
		t.Fatal(err)
	}
	h, err := p.handoff("home", kinds, book)
	if err != nil {
		t.Fatal(err)
	}
	if len(h.WaitFor) != 2 || len(h.Hold) != 1 || len(h.left.pack) != 2 || len(h.right.pack) != 1 {
		t.Fatalf("wrong multiplicities %+v", h)
	}
	for _, w := range h.left.pack {
		if len(w.support) != 2 || slices.Contains(w.support, "a") != slices.Contains(w.support, "d") {
			t.Fatalf("unexpected support %v", w.support)
		}
	}
}

func TestHandoffAppliedOrders(t *testing.T) {
	// The second departure publishes a spare. Check every partial
	// permutation against the wait relation at each successive cut.
	batch := []discoveryEvent{
		{"retire", "a", 2, ""}, {"leave", "b", 3, ""},
		{"leave", "c", 4, ""}, {"join", "d", 5, "x"},
	}
	for mask := range 16 {
		var h Handoff
		for i, e := range batch {
			if mask&(1<<i) == 0 {
				continue
			}
			if i < 2 {
				h.WaitFor = append(h.WaitFor, e)
			} else {
				h.Hold = append(h.Hold, e)
			}
		}
		legal := func(log []discoveryEvent) bool {
			for n := range len(log) + 1 {
				for _, pub := range h.Hold {
					for _, drop := range h.WaitFor {
						if slices.Contains(log[:n], pub) && !slices.Contains(log[:n], drop) {
							return false
						}
					}
				}
			}
			return true
		}
		var visit func([]discoveryEvent)
		visit = func(log []discoveryEvent) {
			enabled, err := h.checkOrder(batch, log)
			if ok := legal(log); (err == nil) != ok {
				t.Fatalf("plan %04b, log %v, legal=%t: %v", mask, log, ok, err)
			}
			var want []discoveryEvent
			for _, e := range batch {
				if !slices.Contains(log, e) {
					more := append(log, e)
					if legal(more) {
						want = append(want, e)
					}
					visit(more)
				}
			}
			if err == nil && (enabled == nil || !slices.Equal(enabled, want)) {
				t.Fatalf("plan %04b, log %v: enabled %v, want %v", mask, log, enabled, want)
			}
		}
		visit(nil)
	}
}
