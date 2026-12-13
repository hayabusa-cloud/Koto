// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"math/bits"
	"slices"
	"testing"

	"code.hybscloud.com/kont"
	"code.hybscloud.com/sess"
)

// One roster owner serializes commitments, transfers and publication.
// Observer identity lives outside the copyable tempo residual.
type publication struct {
	current, candidate *waiting
	left               byte
}

func newPublication(initial waiting) publication {
	return publication{current: &initial, left: byte(len(initial.need))}
}

// Called once on installation of each distinct batch entry. Delivery to
// an observer is separate and can be late, out of order or duplicated.
func (p *publication) record(e change) {
	if p.current != nil && slices.Contains(p.current.need, e) {
		p.left--
	}
}

func (p *publication) prepare() *waiting {
	if p.current == nil || p.candidate != nil {
		return nil
	}
	next := p.current.fresh()
	p.candidate = &next
	return p.candidate
}

// The session identifies a single move of a single publication. Only
// the count travels back. The owner never inspects the remote word.
type moveReceipt struct {
	binding *waiting
	left    byte
}

func (w waiting) remaining() byte {
	return byte(bits.OnesCount64(w.missing))
}

func (p *publication) accept(r moveReceipt) bool {
	return r.left == p.left && p.install(r.binding)
}

func (p *publication) install(binding *waiting) bool {
	if p.candidate == nil || binding != p.candidate {
		return false
	}
	p.current, p.candidate = p.candidate, nil
	return true
}

func (p *publication) publish(who *waiting, plan int) bool {
	if p.current == nil || who != p.current || !who.permits(plan) {
		return false
	}
	p.current, p.candidate = nil, nil
	return true
}

// The two local roles alternate on an otherwise empty bounded queue.
// A receive always follows its matching send.
func advance[A any, O kont.Op[O, A]](t *testing.T, ep *sess.Endpoint, op O) A {
	t.Helper()
	_, pending := sess.Step(kont.ExprPerform(op))
	v, next, err := sess.Advance(ep, pending)
	if next != nil {
		next.Discard()
	}
	if err != nil || next != nil {
		t.Fatalf("unexpected session suspension or fault: %v", err)
	}
	return v
}

func relay(t *testing.T, candidate *waiting) func(uint64) moveReceipt {
	t.Helper()
	owner, peer := sess.New()
	t.Cleanup(func() {
		advance(t, owner, sess.Close{})
		advance(t, peer, sess.Close{})
	})
	return func(word uint64) moveReceipt {
		advance(t, owner, sess.Send[uint64]{Value: word})
		*candidate = candidate.merge(advance(t, peer, sess.Recv[uint64]{}))
		left := candidate.remaining()
		advance(t, peer, sess.Send[byte]{Value: left})
		return moveReceipt{candidate, advance(t, owner, sess.Recv[byte]{})}
	}
}

// The old publisher has learned about Bo by the time a reply to its
// earlier snapshot arrives. It can still publish until the owner switches.
func moveObserver(t *testing.T, p *publication, departure change) {
	t.Helper()
	old := p.current
	next := p.prepare()
	copyWord := relay(t, next)
	early := copyWord(old.missing)
	*old = old.Step(departure)
	if p.accept(early) || p.current != old || !old.permits(1) || next.permits(1) {
		t.Fatal("a delayed reply hid a visible withdrawal")
	}
	ready := copyWord(old.missing)
	duplicate := copyWord(old.missing)
	if !p.accept(ready) || p.accept(duplicate) || p.publish(old, 1) {
		t.Fatal("the move must revoke the old publisher and consume the reply")
	}
	if p.current != next || next.permits(0) || !next.permits(1) {
		t.Fatal("the transferred observer lost a plan decision")
	}
	t.Logf("after %s left: refused %d outstanding, installed at %d", departure.ID, early.left, ready.left)
}

func TestReceiptScope(t *testing.T) {
	a := change{Op: "leave", ID: "Aya", Generation: 1}
	b := change{Op: "leave", ID: "Bo", Generation: 1}
	initial := newWaiting(t, []change{a}, []change{b})
	p := newPublication(initial)
	p.record(a)
	*p.current = p.current.Step(a)
	first := relay(t, p.prepare())(p.current.missing)
	if !p.accept(first) {
		t.Fatal("first move failed")
	}

	// A second move has the same count, but its observer lacks Aya.
	// Another publication has heard only Bo and answers the wrong plan.
	next := p.prepare()
	other := newPublication(initial)
	other.record(b)
	*other.current = other.current.Step(b)
	foreign := relay(t, other.prepare())(other.current.missing)
	if p.prepare() != nil || first.left != foreign.left || p.accept(first) || p.accept(foreign) {
		t.Fatal("an equal count crossed bindings")
	}
	current := relay(t, next)(p.current.missing)
	if !p.accept(current) || !p.current.permits(0) || p.current.permits(1) {
		t.Fatal("the second move lost the individual permissions")
	}

	// Publication can win the race. The outstanding reply cannot
	// replenish the consumed right or authorize another publication.
	old := p.current
	late := relay(t, p.prepare())(old.missing)
	if !p.publish(old, 0) || p.accept(late) || p.publish(old, 0) || p.prepare() != nil {
		t.Fatal("a retired binding acted after publication")
	}
}

func TestReceiptCut(t *testing.T) {
	need := departures()
	for _, size := range []int{0, 1, 6, 64} {
		initial := newWaiting(t, need[:size])
		p := newPublication(initial)
		copyWord := relay(t, p.prepare())
		r := copyWord(p.current.missing)
		if r.left != byte(size) {
			t.Fatalf("size %d: received %d", size, r.left)
		}
		for _, e := range initial.need {
			// The owner installs a withdrawal while the reply is in flight.
			p.record(e)
			if p.accept(r) {
				t.Fatal("reply for a previous visible cut accepted")
			}
			*p.current = p.current.Step(e).Step(e)
			r = copyWord(p.current.missing)
		}
		if r.left != 0 || !p.accept(r) || !p.publish(p.current, 0) {
			t.Fatalf("failed to publish at size %d", size)
		}
	}
}

// Each notice can be absent, visible, copied since the reply or
// already copied when it was sent. The host sees only the old count.
func TestDelayedReceipts(t *testing.T) {
	initial := newWaiting(t, departures()[:6])
	cases := 1 << (2 * len(initial.need))
	for history := range cases {
		p := newPublication(initial)
		next := p.prepare()
		reply := initial
		for i, e := range initial.need {
			stage := (history >> (2 * i)) & 3
			if stage >= 1 {
				p.record(e)
				*p.current = p.current.Step(e)
			}
			if stage >= 2 {
				*next = next.Step(e)
			}
			if stage == 3 {
				reply = reply.Step(e)
			}
		}
		visible := p.current.missing
		old := moveReceipt{next, reply.remaining()}
		if p.accept(old) != (reply.missing == visible) {
			t.Fatalf("incorrect acceptance for history %d", history)
		}
		if p.current != next && p.accept(moveReceipt{next, next.remaining()}) != (next.missing == visible) {
			t.Fatalf("incorrect retry for history %d", history)
		}
		if p.current == next && next.missing != visible {
			t.Fatal("the installed observer is incomplete")
		}
	}
	old, next := initial, initial
	if n := testing.AllocsPerRun(1000, func() {
		p := publication{&old, &next, 0}
		next = old.merge(0)
		if !p.accept(moveReceipt{&next, next.remaining()}) {
			t.Fatal("valid reply refused")
		}
	}); n != 0 {
		t.Fatalf("merge, count and acceptance took %g allocations", n)
	}
	t.Logf("%d delayed replies, zero allocations for merge, count and acceptance", cases)
}
