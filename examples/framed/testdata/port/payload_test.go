// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed

import "testing"

// The existing socket harness expects one admission before close. Drive the
// extra acquisition separately, then exercise the very same handoff cuts.
type ranked struct {
	code SendVerdict
	host Payload
}

func (m *ranked) Step(h *Host) (uint64, bool, bool, error) {
	if m.host.Host == nil {
		m.host.Host = h
		if n, _, done, err := m.code.Step(&m.host); n != 0 || done || err != nil {
			m.host.Host = nil
			return n, false, done, err
		}
	}
	m.host.Host = h
	n, v, done, err := m.code.Step(&m.host)
	return n, v == 1, done, err
}

func TestFramedVerdict(t *testing.T) {
	t.Run("drain", func(t *testing.T) { runSend(t, new(ranked), false) })
	t.Run("stop", func(t *testing.T) { runSend(t, new(ranked), true) })
}
