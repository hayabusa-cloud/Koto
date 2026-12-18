// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package ports

import (
	"testing"

	"code.hybscloud.com/koto/custody"
	court "example.org/linked/court"
	player "example.org/linked/player"
)

// Both players use the same local provider. The connection identifies
// the remote endpoint. A slot belongs to the player until delegation.
type connection struct {
	table *Table
	peer  uint32
	next  *custody.Completion
}

func (c *connection) Poll(o custody.Offer) (r custody.Completion, n uint64, err error) {
	if c.next != nil {
		r, c.next = *c.next, nil
		return r, 1, nil
	}
	r.Position = o.Position
	h := c.table
	switch o.Action {
	case custody.Send:
		r.Peer = c.peer
		if c.peer == 2 {
			n, err = h.Publish(o.Value)
		} else {
			n, err = h.Reply(o.Value)
		}
	case custody.Receive:
		r.Peer = c.peer
		if c.peer == 2 {
			r.Rank, n, err = h.ReadReply()
		} else {
			r.Rank, n, err = h.ReadTurn()
		}
	case custody.Acquire:
		n, err = h.Acquire()
	case custody.Delegate:
		r.Peer = c.peer
		n, err = h.Delegate()
	case custody.Accept:
		r.Peer = c.peer
		n, err = h.Accept()
	case custody.Release:
		n, err = h.Release()
	case custody.Close:
		n, err = h.Close()
	}
	return
}

func TestLinkedTransfer(t *testing.T) {
	var table Table
	a, b := connection{table: &table, peer: 2}, connection{table: &table, peer: 1}
	p := custody.Bind[player.Endpoint](&a)
	q := custody.Bind[court.Endpoint](&b)
	check := func(step func() (uint64, uint32, bool, error), want error, done bool) {
		t.Helper()
		_, rank, end, err := step()
		if end != done || err != want || (done && rank != 2) {
			t.Fatal(rank, end, err)
		}
	}
	check(p.Step, nil, false) // acquire
	check(p.Step, nil, false) // send
	b.next = &custody.Completion{Peer: 2, Rank: 7}
	check(q.Step, custody.ErrCompletion, false)
	b.next = &custody.Completion{Peer: 1, Position: 1}
	check(q.Step, custody.ErrCompletion, false)
	check(q.Step, nil, false) // receive
	check(p.Step, pending, false)
	old := p
	if _, ok := old.Move(&b); ok {
		t.Fatal("changed the physical owner")
	}
	var ok bool
	p, ok = old.Move(&a)
	if !ok {
		t.Fatal("refused the retained owner")
	}
	check(old.Step, custody.ErrWorker, false)
	check(p.Step, pending, false)
	check(q.Step, pending, false)
	if !table.loan.Settle() || table.loan.Settle() {
		t.Fatal("expected one physical completion")
	}
	check(p.Step, nil, false) // delegate
	check(q.Step, nil, false) // accept
	check(q.Step, nil, false) // reply
	check(p.Step, nil, false) // receive
	check(p.Step, nil, true)  // close
	check(q.Step, nil, false) // close
	check(q.Step, nil, true)  // release
	if _, ok := table.cell.Acquire(1, 0); !ok {
		t.Fatal("frame still held")
	}
}

func TestInvalidRank(t *testing.T) {
	c := connection{peer: 1, next: &custody.Completion{Peer: 1, Rank: 7}}
	q := custody.Bind[court.Endpoint](&c)
	for range 2 {
		if _, _, _, err := q.Step(); err != custody.ErrRank {
			t.Fatal(err)
		}
	}
}

func TestLostPublicationReply(t *testing.T) {
	var table Table
	a := connection{table: &table, peer: 2}
	w := custody.Bind[player.Endpoint](&a)
	d, ok := w.Numbered(func(err error) bool { return err == pending })
	if !ok {
		t.Fatal("numbered owner")
	}
	if _, _, _, err := w.Step(); err != custody.ErrWorker {
		t.Fatal("retained unnumbered authority", err)
	}
	for n := uint64(1); n <= 3; n++ {
		r, ok := d.Drive(n)
		if !ok || n < 3 && r.Err != nil || n == 3 && r.Err != pending {
			t.Fatal(r)
		}
		old := d
		d, ok = d.Move(&a)
		if !ok {
			t.Fatal("move")
		}
		if _, ok := old.Drive(n); ok {
			t.Fatal("retired grant")
		}
		if n == 3 && !table.loan.Settle() {
			t.Fatal("loan")
		}
		if replay, ok := d.Drive(n); !ok || replay != r {
			t.Fatal("replay changed after settlement", replay)
		}
	}
	if r, ok := d.Drive(4); !ok || r.Err != nil {
		t.Fatal("expected one transfer", r)
	}
	if _, ok := table.offer.Accept(2); !ok {
		t.Fatal("court did not acquire the frame")
	}
}
