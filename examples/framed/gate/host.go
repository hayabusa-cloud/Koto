// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package gate

import (
	"errors"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/urex"
)

// Host has one owner. The room supplies visits over a local session.
// The player receives replies over a framed connection with one record slot.
type Host struct {
	room    *sess.Endpoint
	wire    writer
	receive *kont.Suspension[Visit]
	second  bool
	allowed bool
	send    *kont.Suspension[urex.Receipt]
	receipt urex.Receipt
}

// NewHost connects the receiving side of the room session to the player's
// one-slot writer. The owner of the I/O loop also drives the gate.
func NewHost(room *sess.Endpoint, frames *urex.Framed, player urex.Endpoint) *Host {
	return &Host{room: room, wire: writer{frames, player}}
}

// SendBool offers the same operation on each retry. Only acceptance resumes it.
func (h *Host) SendBool(open bool) (uint64, error) {
	if h.send == nil {
		_, h.send = takt.Step(kont.ExprPerform(reply{open: open}))
	}
	receipt, next, err := takt.Advance(h.wire, h.send)
	h.send = next
	if err != nil {
		if !iox.IsWouldBlock(err) {
			h.send.Discard()
			h.send = nil
		}
		return 0, err
	}
	h.receipt = receipt
	return 1, nil
}

// Receipt identifies the last accepted frame. Return it after settlement
// to make the single record slot available to the next reply.
func (h *Host) Receipt() urex.Receipt { return h.receipt }

type reply struct {
	kont.Phantom[urex.Receipt]
	open bool
}

type writer struct {
	frames *urex.Framed
	player urex.Endpoint
}

func (w writer) Dispatch(op kont.Operation) (kont.Resumed, error) {
	draft, err := w.frames.Borrow(w.player, 1)
	if err != nil {
		return nil, err
	}
	var bit byte
	if op.(reply).open {
		bit = 1
	}
	draft.Bytes(0)[0] = bit
	record, err := draft.Commit(1)
	if err != nil {
		return nil, errors.Join(err, draft.Abort())
	}
	receipt, err := w.frames.TrySend(w.player, record)
	if err != nil {
		return nil, errors.Join(err, record.Return())
	}
	return receipt, nil
}
