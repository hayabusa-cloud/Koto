// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody

import "testing"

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
