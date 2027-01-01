// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package framed

import (
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/custody"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
)

// RoundHost keeps the frame owner and all issued identities across turns.
// Next is the proposed identity. Last changes only on provider acceptance.
type RoundHost struct {
	Wire       *Host
	Input      *sess.Endpoint
	Next, Last custody.Request
	admissions custody.Admissions
	pending    *kont.Suspension[bool]
	Tag        int
	Bit        bool
}

func (h *RoundHost) SendBool(b bool) (uint64, error) {
	h.Tag = 4
	if b {
		h.Tag = 5
	}
	var progress uint64
	accepted, err := h.admissions.Admit(h.Next, func(custody.Request) (bool, error) {
		n, err := h.Wire.SendBool(b)
		progress = n
		return err == nil, err
	})
	if accepted {
		h.Last = h.Next
	}
	return progress, err
}

func (h *RoundHost) ReceiveBool() (bool, uint64, error) {
	h.Tag = 7
	if h.pending == nil {
		_, h.pending = takt.Step(kont.ExprPerform(sess.Recv[bool]{}))
	}
	b, next, err := sess.Advance(h.Input, h.pending)
	h.pending = next
	if err != nil {
		return false, 0, err
	}
	h.Bit = b
	return b, 1, nil
}

func (h *RoundHost) CloseOutput() (uint64, error) {
	h.Tag = 8
	return h.Wire.CloseOutput()
}

func (h *RoundHost) ReleaseBanner() (uint64, error) {
	h.Tag = 9
	return h.Wire.ReleasePayload()
}
