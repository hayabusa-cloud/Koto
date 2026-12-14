// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"testing"

	"code.hybscloud.com/sess"
)

// Retain one bit alongside the session for this report. Either value
// selects the same key for a label with only one possible report.
func (s replySender) encode(w waiting) (byte, bool) {
	key := s.key(w)
	m := s.table.Labels[key]
	return byte(m), key != s.table.Followup[m][0]
}

func (s replySender) recover(m byte, bit bool) uint64 {
	pair := s.table.Followup[m]
	key := pair[0]
	if bit {
		key = pair[1]
	}
	return s.reported(key)
}

// Translate the decoded key back to the proposal's event order.
// Individual groups in a follow-up table contain just one event.
func (s replySender) reported(key int) uint64 {
	var reported uint64
	for i, mask := range s.masks {
		if key&s.table.Groups[i].Stride != 0 {
			reported |= mask
		}
	}
	return reported
}

// The owner has a snapshot covering Lily, Rose and Aster. Under the
// new plans, Court still needs Iris and Deck still needs Fern. A single
// answer distinguishes Iris alone from the other four departures.
func TestFollowupMove(t *testing.T) {
	old := readJSON[decision](t, "shared-paired-rollout.json", "")
	newer := readJSON[decision](t, "irregular-rollout.json", "")
	log := readJSON[rollout](t, "irregular-plans.json", newer.Applied.Log)
	b := readJSON[batch](t, "shared.json", old.Digest).Handoff
	if old.Digest != newer.Digest {
		t.Fatal("changed batch")
	}
	s := old.Applied.Rollout.Receipts.sender(t, b[:5])
	table := s.index(t)
	empty := withTable(t, b[:5], nil)
	first := empty.Step(b[0])
	cut := empty
	for _, e := range b[2:5] {
		cut = cut.Step(e)
	}
	rest := cut.Step(b[1])
	visible := rest.Step(b[0])
	label, bit := s.encode(first)
	if other, second := s.encode(rest); other != label || second == bit {
		t.Fatal("the reports must share a label and give opposite answers")
	}
	if n := testing.AllocsPerRun(1000, func() {
		m, answer := s.encode(first)
		if s.recover(m, answer) != 1 {
			t.Fatal("Iris was lost")
		}
	}); n != 0 {
		t.Fatalf("encoding and recovery allocated %g objects", n)
	}
	for _, report := range []waiting{first, rest} {
		observer, owner := sess.New()
		m, saved := s.encode(report)
		advance(t, observer, sess.Send[byte]{Value: m})
		m = advance(t, owner, sess.Recv[byte]{})
		var seats [2]publication
		var candidates [2]*waiting
		var requests [2]uint64
		for i, z := range b[7:9] {
			room := publisher(t, newer.Applied.Rollout.Routes, log, z)
			row := withTable(t, b[:5], [][]change{room.need}).masks[0]
			seats[i] = newPublication(room)
			next := seats[i].prepare()
			candidates[i] = next
			for j, e := range b[:5] {
				seats[i].record(e)
				*seats[i].current = seats[i].current.Step(e)
				// Only real deliveries to the candidate change its state.
				if report.missing&cut.missing&(1<<j) == 0 {
					*next = next.Step(e)
				}
			}
			decision, need := table.classify(m, row, visible, cut)
			if decision != ask || need != 1<<i {
				t.Fatalf("%s needs its own outstanding departure", z.ID)
			}
			requests[i] = need
		}

		// No row or event mask travels in the request.
		advance(t, owner, sess.Send[struct{}]{})
		advance(t, observer, sess.Recv[struct{}]{})
		advance(t, observer, sess.Send[bool]{Value: saved})
		heard := s.recover(m, advance(t, owner, sess.Recv[bool]{}))
		advance(t, observer, sess.Close{})
		advance(t, owner, sess.Close{})

		for i, need := range requests {
			z := b[7+i]
			seat, next := &seats[i], candidates[i]
			prior := seat.current
			move := func() bool { return need&^heard == 0 && seat.install(next) }
			want := report.missing&(1<<i) == 0
			if move() != want || move() {
				t.Fatalf("%s transferred incorrectly", z.ID)
			}
			if want {
				if seat.publish(prior, i) || !seat.publish(next, i) || seat.publish(next, i) {
					t.Fatalf("%s must publish once from the new observer", z.ID)
				}
				t.Logf("label %d, retained bit %t: %s moved", m, saved, z.ID)
			} else if seat.publish(next, i) || !seat.publish(prior, i) || seat.install(next) {
				t.Fatalf("%s must keep the original observer through publication", z.ID)
			}
		}
	}
}
