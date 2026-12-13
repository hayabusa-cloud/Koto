// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

// Package resize runs the two ends of a ballot over a one-slot FIFO.
package resize

import (
	"fmt"
	"slices"

	"code.hybscloud.com/iox"
)

// Host owns its scratch buffer independently of the session.
type Host struct {
	slot     chan bool
	scratch  *[1]byte
	messages []bool
	closed   bool
}

// NewPair gives the two roles a shared queue and separate buffers.
func NewPair() [2]*Host {
	slot := make(chan bool, 1)
	return [2]*Host{{slot: slot, scratch: new([1]byte)}, {slot: slot, scratch: new([1]byte)}}
}

// Occupied reports whether retiring the slot would lose an answer.
func (h *Host) Occupied() bool { return len(h.slot) != 0 }

// Finished checks the two ordered answers and both local obligations.
func (h *Host) Finished() bool {
	return h.closed && h.scratch == nil && slices.Equal(h.messages, []bool{true, false})
}

func (h *Host) SendBool(b bool) (uint64, error) {
	select {
	case h.slot <- b:
		h.messages = append(h.messages, b)
		return 1, nil
	default:
		return 0, iox.ErrWouldBlock
	}
}

func (h *Host) ReceiveBool() (bool, uint64, error) {
	select {
	case b := <-h.slot:
		h.messages = append(h.messages, b)
		return b, 1, nil
	default:
		return false, 0, iox.ErrWouldBlock
	}
}

func (h *Host) ReleaseScratch() (uint64, error) {
	if h.scratch == nil {
		return 0, fmt.Errorf("scratch buffer already released")
	}
	h.scratch = nil
	return 0, nil
}

func (h *Host) Close() (uint64, error) {
	if h.closed || len(h.messages) != 2 {
		return 0, fmt.Errorf("unexpected close after %d messages", len(h.messages))
	}
	h.closed = true
	return 0, nil
}
