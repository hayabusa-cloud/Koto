// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package ports

import "errors"

// Each action reports partial progress once before it commits.
type RelayHost struct {
	turns             [4]uint32
	pairs             [4]uint32
	read, sent, calls int
}

var partial = errors.New("partial progress")

func (h *RelayHost) advance() (uint64, error) {
	h.calls++
	if h.calls%2 != 0 {
		return 1, partial
	}
	return 2, nil
}

func (h *RelayHost) Read() (uint32, uint64, error) {
	n, err := h.advance()
	if err != nil {
		return ^uint32(0), n, err
	}
	rank := h.turns[h.read]
	h.read++
	return rank, n, nil
}

func (h *RelayHost) Publish(rank uint32) (uint64, error) {
	h.pairs[h.sent] = rank
	h.sent++
	return h.advance()
}

func (h *RelayHost) Close() (uint64, error) { return h.advance() }
