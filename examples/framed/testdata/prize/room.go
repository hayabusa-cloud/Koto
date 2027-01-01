// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed

import (
	_ "embed"
	"encoding/binary"
	"errors"

	"code.hybscloud.com/kont"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
)

// The compilation reports record both tables. Changing the rule does not
// replace either session, the interrupted receive or the framed senders.
//
//go:embed to-south.json
var toSouth []byte

//go:embed to-north.json
var toNorth []byte

type Room struct {
	Bids           [2]*sess.Endpoint
	Replies        [2]*Host
	Seat, Offer    int
	Input          bool
	receive        *kont.Suspension[bool]
	reader, writer int
}

func (r *Room) ReceiveBool() (bool, uint64, error) {
	r.Seat, r.Offer, r.Input = r.reader, 7, false
	if r.receive == nil {
		_, r.receive = takt.Step(kont.ExprPerform(sess.Recv[bool]{}))
	}
	bit, next, err := sess.Advance(r.Bids[r.reader], r.receive)
	r.receive = next
	if err != nil {
		return false, 0, err
	}
	r.Input = bit
	r.reader = 1 - r.reader
	return bit, 1, nil
}

func (r *Room) SendBool(bit bool) (uint64, error) {
	r.Seat, r.Offer, r.Input = r.writer, 4, false
	if bit {
		r.Offer++
	}
	h := r.Replies[r.writer]
	draft, err := h.Frames.Borrow(h.Endpoint, 4)
	if err != nil {
		return 0, err
	}
	binary.BigEndian.PutUint32(draft.Bytes(0), uint32(r.Offer-4))
	record, err := draft.Commit(4)
	if err != nil {
		return 0, errors.Join(err, draft.Abort())
	}
	receipt, err := h.Frames.TrySend(h.Endpoint, record)
	if err != nil {
		return 0, errors.Join(err, record.Return())
	}
	h.receipt = receipt
	r.writer = 1 - r.writer
	return 4, nil
}
