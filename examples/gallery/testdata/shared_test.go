// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"math/bits"
	"slices"
	"testing"

	"code.hybscloud.com/sess"
)

// Each plan waits for a different departure. Keep the same participants
// and vary only which rooms care about each departure.
func TestSharedPlans(t *testing.T) {
	base := readJSON[decision](t, "shared-base.json", "")
	b := readJSON[batch](t, "shared.json", base.Digest).Handoff
	log := rollout{Format: "koto/rollout/1", Plan: base.Proof.Certificate, Events: []change{}, Commits: []change{}}
	arch, bay, court, deck := b[5], b[6], b[7], b[8]
	for i, hold := range [][]change{
		{arch, bay, court, deck},
		{arch, bay, court, deck},
		{arch, bay, court},
		{arch, bay, deck},
		{arch, court, deck},
	} {
		log.Plans = append(log.Plans, plan{WaitFor: []change{b[i]}, Hold: hold})
	}
	saveLog(t, "shared-plans.json", log)
	log.SnapshotSources = b[:1]
	saveLog(t, "iris-plans.json", log)
	log.SnapshotSources = b[2:3]
	saveLog(t, "lily-plans.json", log)
	log.SnapshotSources = b[:5]
	saveLog(t, "all-plans.json", log)
	log.SnapshotSources = nil
	log.Plans = log.Plans[:4]
	saveLog(t, "partial-plans.json", log)
	log.Plans = nil
	for i, hold := range [][]change{
		{arch, bay, court},
		{arch, bay, deck},
		{arch, court, deck},
		{arch, court},
		{arch, deck},
	} {
		log.Plans = append(log.Plans, plan{WaitFor: []change{b[i]}, Hold: hold})
	}
	saveLog(t, "irregular-plans.json", log)
}

// The three low bits represent selective withdrawals. The other bits
// belong to every row. Order within each group follows the checked routes.
func crossing(t *testing.T) (waiting, []waiting) {
	t.Helper()
	d := readJSON[decision](t, "shared-rollout.json", "")
	if d.Applied == nil || !d.Applied.Rollout.Compatible {
		t.Fatal("expected compatible publication plans")
	}
	log := readJSON[rollout](t, "shared-plans.json", d.Applied.Log)
	routes := d.Applied.Rollout.Routes
	var selective, common []change
	for _, row := range routes {
		switch len(row.Publications) {
		case 3:
			selective = append(selective, row.Withdrawal)
		case 4:
			common = append(common, row.Withdrawal)
		default:
			t.Fatalf("unexpected audience for %s", row.Withdrawal.ID)
		}
	}
	if len(selective) != 3 || len(common) != 2 {
		t.Fatal("expected three selective and two common withdrawals")
	}
	var owners []waiting
	var rows [][]change
	for _, z := range log.Plans[0].Hold {
		next := publisher(t, routes, log, z)
		owners = append(owners, next)
		rows = append(rows, next.need)
	}
	all := withTable(t, slices.Concat(selective, common), rows)
	if !slices.Equal(all.masks, []uint64{31, 27, 29, 30}) {
		t.Fatalf("unexpected local projections %05b", all.masks)
	}
	return all, owners
}

// The observer retains its flags for future updates. Only the receipt
// changes representation. Every pair sees at least one of any two flags.
func pack(w waiting) byte {
	r := byte(bits.OnesCount64(w.missing >> 3))
	x := byte(^w.missing & 7)
	if r > 0 && bits.OnesCount8(x) >= 2 {
		r--
		x ^= 7
	}
	if r == 0 {
		return x
	}
	return 8 + 4*(r-1) + byte(bits.Len8(x))
}

// Read just the owner's common deficit and the flags for its own row.
func matches(label byte, row uint64, visible waiting) bool {
	if label >= 16 {
		return false
	}
	r, x := 0, uint64(label)
	if label >= 8 {
		r = 1 + int(label-8)/4
		x = (1 << (label & 3)) >> 1
	}
	switch bits.OnesCount64(visible.missing>>3) - r {
	case 0:
	case 1:
		x ^= 7
	default:
		return false
	}
	seen := ^visible.missing & 7
	return (x^seen)&row == 0
}

// A single session identifies this set of candidates. The roster owner
// can choose a subset to install after the receipt has been sent.
func TestSharedReply(t *testing.T) {
	all, rows := crossing(t)
	d := readJSON[decision](t, "shared-rollout.json", "")
	table := d.Applied.Rollout.Receipts
	sender := table.sender(t, all.need)
	log := readJSON[rollout](t, "shared-plans.json", d.Applied.Log)
	var seats [4]publication
	var candidates [4]*waiting
	var owners [4]replyView
	for i, row := range rows {
		seats[i] = newPublication(row)
		candidates[i] = seats[i].prepare()
		owners[i] = table.owner(t, log.Plans[0].Hold[i], row.need)
	}
	observer, roster := sess.New()
	defer advance(t, observer, sess.Close{})
	defer advance(t, roster, sess.Close{})
	copied := all
	copyNotice := func(e change) {
		copied = copied.Step(e)
		for i, w := range candidates {
			if seats[i].candidate == w {
				*w = w.Step(e)
			}
		}
	}
	record := func(e change) {
		for i := range seats {
			owners[i] = owners[i].Step(e)
			seats[i].record(e)
			*seats[i].current = seats[i].current.Step(e)
		}
	}
	for _, e := range all.need[:2] {
		record(e)
		copyNotice(e)
	}
	advance(t, observer, sess.Send[byte]{Value: sender.label(copied)})
	record(all.need[2])
	reply := advance(t, roster, sess.Recv[byte]{})
	accept := func(i int) bool {
		return owners[i].accepts(reply) && seats[i].install(candidates[i])
	}
	old := seats[1].current
	if accept(0) || accept(2) || accept(3) || !accept(1) || accept(1) || seats[1].publish(old, 2) {
		t.Fatal("only Bay can move, once, after Aster leaves")
	}
	// A common departure must never make the old label acceptable again.
	record(all.need[3])
	if accept(0) || accept(2) || accept(3) {
		t.Fatal("a common withdrawal disguised a stale reply")
	}
	copyNotice(all.need[3])
	copyNotice(all.need[2])
	advance(t, observer, sess.Send[byte]{Value: sender.label(copied)})
	reply = advance(t, roster, sess.Recv[byte]{})
	for i := range seats {
		if i != 1 && !accept(i) {
			t.Fatalf("publication %d failed to move", i)
		}
		if seats[i].publish(candidates[i], 1) || !seats[i].publish(candidates[i], 0) {
			t.Fatal("the installed observer lost a plan decision")
		}
	}
	t.Log("Bay moved on the first receipt. Arch, Court and Deck moved on the second.")
}

// The four publishers share an in-flight reply. Lily's withdrawal is in
// the snapshot. Aster leaves later, while the first reply is in transit.
func TestSnapshotMove(t *testing.T) {
	d := readJSON[decision](t, "lily-rollout.json", "")
	log := readJSON[rollout](t, "lily-plans.json", d.Applied.Log)
	b := readJSON[batch](t, "shared.json", d.Digest).Handoff
	lily, aster := b[2], b[4]
	table := d.Applied.Rollout.Receipts
	sender := table.sender(t, b[:5])
	report := withTable(t, b[:5], nil)
	observer, roster := sess.New()
	defer advance(t, observer, sess.Close{})
	defer advance(t, roster, sess.Close{})
	var seats [4]publication
	var owners [4]replyView
	var next [4]*waiting
	var snapshot [4]waiting
	for i, z := range b[5:] {
		row := publisher(t, d.Applied.Rollout.Routes, log, z)
		seats[i] = newPublication(row)
		next[i] = seats[i].prepare()
		owners[i] = table.owner(t, z, row.need)
	}
	record := func(e change) {
		for i := range seats {
			seats[i].record(e)
			*seats[i].current = seats[i].current.Step(e)
			owners[i] = owners[i].Step(e)
		}
	}
	advance(t, observer, sess.Send[byte]{Value: sender.label(report)})
	record(lily)
	for i := range seats {
		snapshot[i] = *seats[i].current
	}
	record(aster)
	reply := advance(t, roster, sess.Recv[byte]{})
	move := func(i int, saved waiting) bool {
		seat := &seats[i]
		need, ok := owners[i].repair(reply)
		if !ok || need&saved.missing != 0 || seat.candidate != next[i] {
			return false
		}
		*next[i] = next[i].merge(saved.missing)
		return seat.install(next[i])
	}
	old := seats[1].current
	if move(1, snapshot[1].fresh()) || !move(1, snapshot[1]) || move(1, snapshot[1]) ||
		seats[1].publish(old, 2) {
		t.Fatal("Bay needs Lily's notice and can move exactly once")
	}
	for _, i := range []int{0, 2, 3} {
		if move(i, snapshot[i]) {
			t.Fatal("the snapshot cannot supply Aster's withdrawal")
		}
		*next[i] = next[i].Step(aster)
	}
	report = report.Step(aster)
	advance(t, observer, sess.Send[byte]{Value: sender.label(report)})
	reply = advance(t, roster, sess.Recv[byte]{})
	for i := range seats {
		if i != 1 && !move(i, snapshot[i]) {
			t.Fatalf("%s rejected the second reply", b[i+5].ID)
		}
		if seats[i].publish(next[i], 1) || !seats[i].publish(next[i], 2) {
			t.Fatal("the installed observer must distinguish Fern from Lily")
		}
	}
	t.Log("One snapshot supplied Lily's departure. Bay moved first. Arch, Court and Deck needed a reply covering Aster.")
}

// Enumerate the owner views independently. Facts outside the selected
// row may be missing from either view, even on the visible side.
func TestSharedAlphabet(t *testing.T) {
	all, rows := crossing(t)
	project := func(w waiting, seen int) waiting {
		for i, e := range all.need {
			if seen&(1<<i) != 0 {
				w = w.Step(e).Step(e)
			}
		}
		return w
	}
	labels := map[byte]bool{}
	var table [32]byte
	counts := map[[4]byte]bool{}
	checks := 0
	for a := range 32 {
		msg := pack(project(all, a))
		table[a] = msg
		labels[msg] = true
		var vector [4]byte
		for i, row := range rows {
			replica := project(row, a)
			vector[i] = replica.remaining()
			for v := range 32 {
				owner := project(row, v)
				if owner.missing&^replica.missing != 0 {
					continue
				}
				checks++
				same := true
				for g := range row.masks {
					same = same && replica.permits(g) == owner.permits(g)
				}
				if matches(msg, all.masks[i], project(all, v)) != same {
					t.Fatalf("row %d: copied %05b, visible %05b, receipt %d", i, a, v, msg)
				}
			}
		}
		counts[vector] = true
	}
	if len(labels) != 16 || len(counts) != 24 || checks != 1215 {
		t.Fatalf("%d labels, %d count vectors, %d comparisons", len(labels), len(counts), checks)
	}
	saveLog(t, "shared-labels.json", table)
	w := all.Step(all.need[0]).Step(all.need[1])
	if n := testing.AllocsPerRun(1000, func() {
		if !matches(pack(w), all.masks[1], w) {
			t.Fatal("current receipt rejected")
		}
	}); n != 0 {
		t.Fatalf("pack and compare allocated %g objects", n)
	}
	t.Logf("%d local comparisons, %d count vectors, %d labels, zero allocations for pack and compare", checks, len(counts), len(labels))
}
