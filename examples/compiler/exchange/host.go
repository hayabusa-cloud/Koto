// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package exchange demonstrates a finite in-memory protocol. It does not model
// a kernel request, a network transport, or physical descriptor retirement.
package exchange

type Host struct {
	Trace    [4]byte
	Count    int
	Sent     bool
	Progress uint64
	Pending  error
}

func (h *Host) record(action byte) (uint64, error) {
	if h.Pending != nil {
		return h.Progress, h.Pending
	}
	h.Trace[h.Count] = action
	h.Count++
	return h.Progress, nil
}

func (h *Host) SendBool(value bool) (uint64, error) {
	if h.Pending == nil {
		h.Sent = value
	}
	return h.record(1)
}
func (h *Host) ReceiveUnit() (uint64, error)    { return h.record(2) }
func (h *Host) CloseSession() (uint64, error)   { return h.record(3) }
func (h *Host) ReleasePayload() (uint64, error) { return h.record(4) }
