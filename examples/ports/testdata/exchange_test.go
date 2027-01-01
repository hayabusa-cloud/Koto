// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package ports

import (
	"encoding/binary"
	"testing"

	"code.hybscloud.com/koto/custody"
	"example.org/linked/court"
	"example.org/linked/player"
)

// The two roles have different positions for the same turn. Route data
// through a mailbox and ownership through the original table. Both use
// the exchange numbers supplied by the linked roles.
type mailbox struct {
	table    *Table
	from, to uint32
	in       *custody.Delivery
	out      custody.Delivery
	sent     int
}

func (m *mailbox) Local(o custody.Offer) (c custody.Completion, n uint64, err error) {
	c.Position = o.Position
	switch o.Action {
	case custody.Acquire:
		n, err = m.table.Acquire()
	case custody.Release:
		n, err = m.table.Release()
	case custody.Close:
		n, err = m.table.Close()
	default:
		panic("unexpected local action")
	}
	return
}

func (m *mailbox) Exchange(id uint32, o custody.Offer) (d custody.Delivery, n uint64, err error) {
	if o.Peer != m.to {
		panic("unexpected peer")
	}
	d = custody.Delivery{Exchange: id, Peer: m.to}
	switch o.Action {
	case custody.Send:
		if m.from == 1 {
			n, err = m.table.Publish(o.Value)
		} else {
			n, err = m.table.Reply(o.Value)
		}
	case custody.Delegate:
		n, err = m.table.Delegate()
	case custody.Receive, custody.Accept:
		if m.in == nil {
			return d, 0, pending
		}
		packet := *m.in
		m.in = nil
		// Never accept a resource on the strength of a delayed data packet.
		if o.Action == custody.Accept && packet.Exchange == id && packet.Peer == m.to {
			_, err = m.table.Accept()
		}
		return packet, 1, err
	default:
		panic("unexpected network action")
	}
	if err == nil {
		m.out = custody.Delivery{Exchange: id, Peer: m.from, Rank: o.Value}
		m.sent++
	}
	return
}

func TestRoutedTransfer(t *testing.T) {
	var table Table
	a := mailbox{table: &table, from: 1, to: 2}
	b := mailbox{table: &table, from: 2, to: 1}
	p := custody.BindRouted[player.Endpoint](&a)
	q := custody.BindRouted[court.Endpoint](&b)
	step := func(poll func() (uint64, uint32, bool, error), want error, final bool) {
		t.Helper()
		n, v, done, err := poll()
		if err != want || done != final || done && v != 2 || err == custody.ErrCompletion && n != 1 {
			t.Fatalf("progress=%d result=%d done=%t err=%v", n, v, done, err)
		}
	}
	step(p.Step, nil, false) // acquire
	step(p.Step, nil, false) // publish turn
	turn := a.out
	if turn.Exchange != 0 || turn.Rank != 6 {
		t.Fatal(turn)
	}
	step(p.Step, pending, false) // the frame is still on loan
	if allocs := testing.AllocsPerRun(1000, func() {
		if _, _, done, err := p.Step(); err != pending || done {
			t.Fatal("lost the pending transfer", err)
		}
	}); allocs != 0 {
		t.Fatalf("pending transfer allocated %v times per poll", allocs)
	}
	old := p
	var ok bool
	p, ok = old.Move(&a)
	if !ok || !table.loan.Settle() || table.loan.Settle() {
		t.Fatal("expected one settlement through replacement")
	}
	step(old.Step, custody.ErrWorker, false)
	step(p.Step, nil, false) // delegate
	frame := a.out
	if frame.Exchange != 1 || a.sent != 2 {
		t.Fatal(frame, a.sent)
	}
	// The carrier delivers the frame first. Keep it for the right offer.
	b.in = &frame
	step(q.Step, custody.ErrCompletion, false)
	wrong := turn
	wrong.Peer = 2
	wrong.Rank = 7 // malformed, but from a different peer
	b.in = &wrong
	step(q.Step, custody.ErrCompletion, false)
	b.in = &turn
	step(q.Step, nil, false)
	b.in = &turn // duplicate data must not accept the transfer
	step(q.Step, custody.ErrCompletion, false)
	b.in = &frame
	step(q.Step, nil, false)
	step(q.Step, nil, false)
	if b.out.Exchange != 2 || b.sent != 1 {
		t.Fatal(b.out, b.sent)
	}
	a.in = &b.out
	step(p.Step, nil, false)
	step(p.Step, nil, true)
	step(q.Step, nil, false)
	step(q.Step, nil, true)
	if _, ok := table.cell.Acquire(1, 0); !ok {
		t.Fatal("frame still held")
	}
}

func TestRoutedRank(t *testing.T) {
	packet := custody.Delivery{Peer: 1, Exchange: 1, Rank: 7}
	b := mailbox{to: 1, in: &packet}
	q := custody.BindRouted[court.Endpoint](&b)
	if n, _, done, err := q.Step(); err != custody.ErrCompletion || n != 1 || done {
		t.Fatal("interpreted a rank from a future exchange", n, done, err)
	}
	packet.Exchange = 0
	b.in = &packet
	for range 2 {
		if _, _, _, err := q.Step(); err != custody.ErrRank {
			t.Fatal("expected terminal rank failure", err)
		}
	}
}

// This carrier reads the exchange number and the rank in separate polls.
// Only the owner keeps the unfinished message.
type splitTurn struct {
	input  []byte
	header uint32
}

func (*splitTurn) Local(custody.Offer) (custody.Completion, uint64, error) {
	panic("unexpected local action")
}

func (s *splitTurn) Exchange(id uint32, o custody.Offer) (custody.Delivery, uint64, error) {
	if o.Action != custody.Receive || id != 0 {
		panic("advanced before reading the turn")
	}
	word := binary.BigEndian.Uint32(s.input)
	s.input = s.input[4:]
	if len(s.input) == 4 {
		s.header = word
		return custody.Delivery{}, 4, pending
	}
	return custody.Delivery{Exchange: s.header, Peer: 1, Rank: word}, 4, nil
}

func TestRoutedPartialRead(t *testing.T) {
	b := splitTurn{input: []byte{0, 0, 0, 0, 0, 0, 0, 6}}
	driver, ok := custody.BindRouted[court.Endpoint](&b).Numbered(func(err error) bool { return err == pending })
	if !ok {
		t.Fatal("numbered owner")
	}
	first, ok := driver.Drive(1)
	if !ok || first.Progress != 4 || first.Err != pending || first.Done {
		t.Fatal(first)
	}
	next, ok := driver.Move(&b)
	if !ok {
		t.Fatal("move")
	}
	if replay, ok := next.Drive(1); !ok || replay != first || len(b.input) != 4 {
		t.Fatal("replay consumed more input", replay, b.input)
	}
	if last, ok := next.Drive(2); !ok || last.Err != nil || last.Progress != 4 || last.Done || len(b.input) != 0 {
		t.Fatal("incomplete turn", last, b.input)
	}
}
