// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package relay

import (
	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/tempo"
)

// Observe commits only. Neither counter holds a session or a suspension.
type event uint8

const (
	sent event = iota
	received
)

type commit struct {
	op  event
	bit bool
}

type count struct {
	on   event
	bits int
	last bool
}

func (c count) Observe() count { return c }
func (c count) Step(e commit) count {
	if c.on == e.op {
		c.last = e.bit
		c.bits++
	}
	return c
}

type lane struct {
	tx, rx  *sess.Endpoint
	width   int
	history tempo.Product[count, count, commit, count, count]
}

func route(width int) *lane {
	tx, rx := sess.New()
	return &lane{tx, rx, width, tempo.Both(count{on: sent}, count{on: received})}
}

func (q *lane) depth() int {
	totals := q.history.Observe()
	return totals.Left.bits - totals.Right.bits
}

// One worker owns the routes. Logical widths stay within the session
// transport's physical capacity.
type Host struct {
	in, out *lane
}

func perform[O kont.Op[O, A], A any](ep *sess.Endpoint, op O) (A, error) {
	_, pending := takt.Step(kont.ExprPerform(op))
	value, next, err := sess.Advance(ep, pending)
	if next != nil {
		next.Discard()
	}
	return value, err
}

func (h *Host) SendBool(bit bool) (uint64, error) {
	q := h.out
	if q.depth() == q.width {
		return 0, iox.ErrWouldBlock
	}
	if _, err := perform(q.tx, sess.Send[bool]{Value: bit}); err != nil {
		return 0, err
	}
	q.history = q.history.Step(commit{sent, bit})
	return 1, nil
}

func (h *Host) ReceiveBool() (bool, uint64, error) {
	q := h.in
	if q.depth() == 0 {
		return false, 0, iox.ErrWouldBlock
	}
	bit, err := perform(q.rx, sess.Recv[bool]{})
	if err != nil {
		return false, 0, err
	}
	q.history = q.history.Step(commit{received, bit})
	return bit, 1, nil
}
