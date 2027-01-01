// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

// Package framed binds one checked send to the native framed provider.
package framed

import "code.hybscloud.com/urex"

// The final byte occupies its own provider block.
const payloadSize = 8193

// Host and its machine have one serialized owner throughout the send.
type Host struct {
	Frames   *urex.Framed
	Endpoint urex.Endpoint
	receipt  urex.Receipt
	issued   map[urex.Record]struct{}
}

// SendBool commits the source send when the provider accepts the record.
func (h *Host) SendBool(value bool) (uint64, error) {
	draft, err := h.Frames.Borrow(h.Endpoint, payloadSize)
	if err != nil {
		return 0, err
	}
	var bit byte
	if value {
		bit = 1
	}
	for i := range 2 {
		block := draft.Bytes(i)
		for j := range block {
			block[j] = bit
		}
	}
	record, err := draft.Commit(payloadSize)
	if err != nil {
		_ = draft.Abort()
		return 0, err
	}
	// Only the identity survives settlement. A refused record still belongs
	// to this call, so return it without issuing another send.
	if _, used := h.issued[record]; used {
		_ = record.Return()
		return 0, urex.ErrInvalidParam
	}
	receipt, err := h.Frames.TrySend(h.Endpoint, record)
	if err != nil {
		_ = record.Return()
		return 0, err
	}
	if h.issued == nil {
		h.issued = make(map[urex.Record]struct{})
	}
	h.issued[record] = struct{}{}
	h.receipt = receipt
	return 0, nil
}

// CloseOutput disallows new records while the accepted send drains.
func (h *Host) CloseOutput() (uint64, error) {
	return 0, h.Frames.End(h.Endpoint, urex.Output)
}

// ReleasePayload consumes the exact accepted receipt after native settlement.
func (h *Host) ReleasePayload() (uint64, error) {
	return 0, h.receipt.Return()
}
