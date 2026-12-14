// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package ports

import (
	"errors"

	"code.hybscloud.com/koto/custody"
)

// A single owner services both roles. At admission the event is visible, but
// the host retains the physical frame until the last completion arrives.
type Table struct {
	cell           custody.Slot[uint32]
	player, court  custody.Claim[uint32]
	offer          custody.Transfer[uint32]
	loan           custody.Loan[uint32]
	event, reply   uint32
	visible, ready bool
}

var pending = errors.New("not ready")

func (h *Table) Acquire() (uint64, error) {
	c, ok := h.cell.Acquire(1, 0)
	if !ok {
		return 0, pending
	}
	h.player = c
	return 0, nil
}

func (h *Table) Publish(v uint32) (uint64, error) {
	addr, l, ok := h.player.Borrow()
	if !ok {
		return 0, pending
	}
	*addr = v
	h.loan, h.event, h.visible = l, v, true
	return 1, nil
}

func (h *Table) ReadTurn() (uint32, uint64, error) {
	if !h.visible {
		return 0, 0, pending
	}
	h.visible = false
	return h.event, 1, nil
}

func (h *Table) Delegate() (uint64, error) {
	t, ok := h.player.Delegate(2)
	if !ok {
		return 0, pending
	}
	h.offer = t
	return 0, nil
}

func (h *Table) Accept() (uint64, error) {
	c, ok := h.offer.Accept(2)
	if !ok {
		return 0, pending
	}
	h.court = c
	return 0, nil
}

func (h *Table) Reply(v uint32) (uint64, error) {
	addr, loan, ok := h.court.Borrow()
	if !ok {
		return 0, pending
	}
	*addr = v
	h.reply, h.ready = *addr, true
	loan.Settle()
	return 1, nil
}

func (h *Table) ReadReply() (uint32, uint64, error) {
	if !h.ready {
		return 0, 0, pending
	}
	h.ready = false
	return h.reply, 1, nil
}

func (h *Table) Release() (uint64, error) {
	if _, ok := h.court.Release(); !ok {
		return 0, pending
	}
	return 0, nil
}

func (*Table) Close() (uint64, error) { return 0, nil }
