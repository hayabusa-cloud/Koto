// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package branching demonstrates a finite received-value protocol.
package branching

import "errors"

var ErrPending = errors.New("pending")

// Host is a deterministic action-contract example, not a network adapter.
type Host struct {
	Reply    bool
	Pending  bool
	Sent     bool
	Closed   bool
	Released bool
	Calls    int
}

func (h *Host) ReceiveBool() (bool, uint64, error) {
	h.Calls++
	if h.Pending {
		h.Pending = false
		return !h.Reply, 2, ErrPending
	}
	return h.Reply, 1, nil
}

func (h *Host) SendBool(value bool) (uint64, error) {
	h.Calls++
	h.Sent = value
	return 1, nil
}

func (h *Host) Close() (uint64, error) {
	h.Calls++
	h.Closed = true
	return 0, nil
}

func (h *Host) ReleasePayload() (uint64, error) {
	h.Calls++
	h.Released = true
	return 0, nil
}
