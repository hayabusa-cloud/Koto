// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody

import "testing"

func TestTakeAll(t *testing.T) {
	var a, b Slot[uint32]
	give := func(s *Slot[uint32], word uint32) Transfer[uint32] {
		c, ok := s.Acquire(1, word)
		if !ok {
			t.Fatal("acquire")
		}
		tr, ok := c.Delegate(2)
		if !ok {
			t.Fatal("delegate")
		}
		return tr
	}
	x, y := give(&a, 11), give(&b, 22)
	in := []Transfer[uint32]{y, x}
	dst := [2]uint32{3, 4}
	if !CanTakeAll(2, in) || TakeAll(1, in, dst[:]) || TakeAll(2, in, dst[:1]) ||
		TakeAll(2, []Transfer[uint32]{x, {}}, dst[:]) ||
		TakeAll(2, []Transfer[uint32]{x, x}, dst[:]) || dst != [2]uint32{3, 4} {
		t.Fatal("invalid batch committed", dst)
	}
	if !TakeAll(2, in, dst[:]) || dst != [2]uint32{22, 11} || CanTakeAll(2, in) {
		t.Fatal("wrong order or replay", dst)
	}
	z, w := give(&a, 33), give(&b, 44)
	if TakeAll(2, []Transfer[uint32]{z, y}, dst[:]) || dst != [2]uint32{22, 11} {
		t.Fatal("stale second ticket consumed a fresh first ticket", dst)
	}
	if !TakeAll(2, []Transfer[uint32]{z, w}, dst[:]) || dst != [2]uint32{33, 44} {
		t.Fatal("fresh generations", dst)
	}
}

func TestBorrowTransferReuse(t *testing.T) {
	var s Slot[int]
	a, ok := s.Acquire(0, 42)
	if !ok {
		t.Fatal("acquire")
	}
	if _, ok := s.Acquire(1, 6); ok {
		t.Fatal("overwrite")
	}
	if _, ok := a.Delegate(0); ok {
		t.Fatal("self")
	}
	x, l, ok := a.Borrow()
	if !ok || *x != 42 {
		t.Fatal("borrow")
	}
	if _, ok := a.Release(); ok {
		t.Fatal("early release")
	}
	if _, ok := a.Delegate(1); ok {
		t.Fatal("early delegation")
	}
	if !l.Settle() {
		t.Fatal("settle")
	}
	_, m, ok := a.Borrow()
	if !ok || l.Settle() || !m.Settle() {
		t.Fatal("stale completion")
	}
	o, ok := a.Delegate(1)
	if !ok {
		t.Fatal("delegate")
	}
	if _, ok := o.Accept(2); ok {
		t.Fatal("wrong recipient")
	}
	if _, ok := a.Release(); ok {
		t.Fatal("already delegated")
	}
	b, ok := o.Accept(1)
	if !ok {
		t.Fatal("accept")
	}
	if _, ok := o.Accept(1); ok {
		t.Fatal("double acceptance")
	}
	if _, ok := a.Release(); ok {
		t.Fatal("old sender")
	}
	if v, ok := b.Release(); !ok || v != 42 {
		t.Fatal(v)
	}
	c, ok := s.Acquire(0, 13)
	if !ok {
		t.Fatal("reuse")
	}
	if _, ok := b.Release(); ok {
		t.Fatal("ABA")
	}
	if v, ok := c.Release(); !ok || v != 13 {
		t.Fatal(v)
	}
}
