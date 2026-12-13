// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package beacon drives a single referee from admitted player events.
package beacon

import (
	"code.hybscloud.com/iox"
	"code.hybscloud.com/tempo"
)

// The host advances this clock only from trusted ticks. A timeout remains
// observable until the owner commits the round's expiry and opens a new one.
type deadline uint8

var _ tempo.Residual[deadline, struct{}, bool] = deadline(0)

func (d deadline) Observe() bool { return d == 0 }
func (d deadline) Step(struct{}) deadline {
	if d == 0 {
		return 0
	}
	return d - 1
}

// Host accepts one event at a time. A retry retains the current payload.
type Host struct {
	input, remaining uint8
	reply, written   uint8
	wait             bool
	pending          bool
}

func (h *Host) ReceiveBool() (bool, uint64, error) {
	if h.remaining == 0 || h.wait {
		return true, 0, iox.ErrWouldBlock
	}
	h.remaining--
	return h.input&(1<<h.remaining) != 0, 1, nil
}

func (h *Host) SendBool(bit bool) (uint64, error) {
	if h.wait {
		h.pending = bit
		return 0, iox.ErrWouldBlock
	}
	h.reply <<= 1
	if bit {
		h.reply++
	}
	h.written++
	return 1, nil
}
