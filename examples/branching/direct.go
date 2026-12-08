// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package branching

// Direct is an independent implementation of the same receive/echo/close/
// release plan. Its control state retains the received Boolean across polls.
type Direct struct {
	phase uint8
	value bool
}

func (d *Direct) Step(h *Host) (progress uint64, result bool, done bool, err error) {
	switch d.phase {
	case 0:
		value, n, err := h.ReceiveBool()
		if err != nil {
			return n, false, false, err
		}
		d.value, d.phase = value, 1
		return n, false, false, nil
	case 1:
		n, err := h.SendBool(d.value)
		if err != nil {
			return n, false, false, err
		}
		d.phase = 2
		return n, false, false, nil
	case 2:
		n, err := h.Close()
		if err != nil {
			return n, false, false, err
		}
		d.phase = 3
		return n, false, false, nil
	case 3:
		n, err := h.ReleasePayload()
		if err != nil {
			return n, false, false, err
		}
		d.phase = 4
		return n, d.value, true, nil
	default:
		return 0, d.value, true, nil
	}
}
