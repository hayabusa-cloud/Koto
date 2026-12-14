// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"math/bits"
	"testing"

	"code.hybscloud.com/koto/receipt"
	"code.hybscloud.com/sess"
)

// Three independent rosters. Cy's gallery has two departures. The
// other two galleries have five each and different snapshot policies.
func TestSeparate(t *testing.T) {
	var tables []receipt.Table
	for _, name := range []string{"strict", "shared-paired", "lily-paired"} {
		d := readJSON[decision](t, name+"-rollout.json", "")
		tables = append(tables, d.Applied.Rollout.Receipts.Table)
	}
	sites, err := receipt.Separate(tables...)
	if err != nil {
		t.Fatal(err)
	}
	if sites[0].Retains() || !sites[1].Retains() || sites[2].Retains() ||
		sites[0].Size()*sites[1].Size()*sites[2].Size() != 2560 {
		t.Fatal("expected the shared gallery to keep the answer")
	}
	for i := range 4 {
		for j := range 32 {
			for k := range 32 {
				keys := [3]int{i, j, k}
				var labels [3]int
				var bit bool
				for s, site := range sites {
					m, answer := site.Encode(keys[s])
					if site.Project(m) != tables[s].Labels[keys[s]] {
						t.Fatal("wrong first label", s, keys)
					}
					labels[s] = m
					if site.Retains() {
						bit = answer
					}
				}
				for s, site := range sites {
					if site.Decode(labels[s], bit) != keys[s] {
						t.Fatal("wrong report", s, keys)
					}
				}
			}
		}
	}
}

// Two instances of the gallery have independent sessions and rosters.
// The second allows Lily's departure in the original snapshot.
func TestPlacement(t *testing.T) {
	east := readJSON[decision](t, "shared-paired-rollout.json", "")
	west := readJSON[decision](t, "lily-paired-rollout.json", "")
	newer := readJSON[decision](t, "irregular-rollout.json", "")
	if east.Digest != west.Digest || east.Digest != newer.Digest {
		t.Fatal("changed batch")
	}
	b := readJSON[batch](t, "shared.json", east.Digest).Handoff
	log := readJSON[rollout](t, "irregular-plans.json", newer.Applied.Log)
	sites := [2]replySender{
		east.Applied.Rollout.Receipts.sender(t, b[:5]),
		west.Applied.Rollout.Receipts.sender(t, b[:5]),
	}
	p, err := receipt.Compose(sites[0].table.Table, sites[1].table.Table)
	if err != nil {
		t.Fatal(err)
	}
	left, right := p.Split()
	separate := left.Size() * right.Size()
	if p.Size() != 560 || separate != 640 || !left.Retains() || right.Retains() {
		t.Fatal("unexpected placement", p.Size(), left.Size(), right.Size())
	}
	// With a seven-way destination in the same field, the distinction
	// between alphabet sizes also changes the required number of bits.
	if bits.Len(uint(7*p.Size()-1)) != 12 || bits.Len(uint(7*separate-1)) != 13 {
		t.Fatal("incorrect packed width")
	}
	var packets [32 * 32][2]int
	for x := range 32 {
		for y := range 32 {
			m, answer := p.Encode(x, y)
			packets[32*x+y][0] = m
			if answer {
				packets[32*x+y][1] = 1
			}
			i, j := p.Project(m)
			if i != sites[0].table.Labels[x] || j != sites[1].table.Labels[y] {
				t.Fatal("lost a local decision", x, y)
			}
			u, v := p.Decode(m, answer)
			l, keep := left.Encode(x)
			r, _ := right.Encode(y)
			if u != x || v != y || left.Decode(l, keep) != x || right.Decode(r, keep) != y {
				t.Fatal("lost a report", x, y)
			}
			// When the receiving owner may see the full reports, the
			// original ten bits already fit the shortest fixed field.
			word := uint16(x)<<5 + uint16(y)
			a, b := int(word>>5), int(word&31)
			if word >= 1<<10 || a != u || b != v ||
				sites[0].table.Labels[a] != i || sites[1].table.Labels[b] != j {
				t.Fatal("direct field changed a publisher's observation", word)
			}
		}
	}
	saveLog(t, "packets.json", packets)
	if n := testing.AllocsPerRun(1000, func() {
		m, retained := p.Encode(1, 30)
		if x, y := p.Decode(m, retained); x != 1 || y != 30 {
			t.Fatal("wrong inverse")
		}
	}); n != 0 {
		t.Fatalf("packing and recovery allocated %g objects", n)
	}

	empty := withTable(t, b[:5], nil)
	cut := empty
	for _, e := range b[2:5] {
		cut = cut.Step(e)
	}
	first, rest := empty.Step(b[0]), cut.Step(b[1])
	visible := rest.Step(b[0])
	// Both cases send the same initial message. Only the later answer
	// identifies which site's Court has actually received Iris.
	for _, reports := range [][2]waiting{{first, rest}, {rest, first}} {
		observer, owner := sess.New()
		m, saved := p.Encode(sites[0].key(reports[0]), sites[1].key(reports[1]))
		advance(t, observer, sess.Send[uint16]{Value: uint16(m)})
		got := int(advance(t, owner, sess.Recv[uint16]{}))
		i, j := p.Project(got)
		if got != 440 || i != 1 || j != 1 {
			t.Fatal("unexpected first message", got, i, j)
		}
		var seats [2]publication
		var need [2]uint64
		for k, label := range [2]int{i, j} {
			room := publisher(t, newer.Applied.Rollout.Routes, log, b[7])
			row := withTable(t, b[:5], [][]change{room.need}).masks[0]
			seat := &seats[k]
			*seat = newPublication(room)
			next := seat.prepare()
			for pos, e := range b[:5] {
				seat.record(e)
				*seat.current = seat.current.Step(e)
				if reports[k].missing&cut.missing&(1<<pos) == 0 {
					*next = next.Step(e)
				}
			}
			result, askFor := sites[k].index(t).classify(byte(label), row, visible, cut)
			if result != ask || askFor != 1 {
				t.Fatal("expected an outstanding Iris notice", result, askFor)
			}
			need[k] = askFor
		}
		advance(t, owner, sess.Send[struct{}]{})
		advance(t, observer, sess.Recv[struct{}]{})
		advance(t, observer, sess.Send[bool]{Value: saved})
		x, y := p.Decode(got, advance(t, owner, sess.Recv[bool]{}))
		advance(t, observer, sess.Close{})
		advance(t, owner, sess.Close{})
		for k, key := range [2]int{x, y} {
			seat := &seats[k]
			prior, next := seat.current, seat.candidate
			move := need[k]&^sites[k].reported(key) == 0 && seat.install(next)
			if move != (reports[k].missing&1 == 0) {
				t.Fatal("wrong publisher moved", k)
			}
			if move && (seat.install(next) || seat.publish(prior, 0)) {
				t.Fatal("duplicate or stale installation", k)
			}
			if !seat.publish(seat.current, 0) || seat.publish(prior, 0) || seat.publish(next, 0) {
				t.Fatal("Court must publish once", k)
			}
		}
		t.Logf("first message %d, answer %t, Court moved at site %d", got, saved, reports[0].missing&1)
	}
}
