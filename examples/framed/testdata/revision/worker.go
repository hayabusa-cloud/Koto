// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed

import (
	_ "embed"
	"encoding/json"

	"code.hybscloud.com/urex"
)

//go:embed forward.json
var forward []byte

//go:embed back.json
var back []byte

var moves [2][]*uint32

func init() {
	for i, data := range [][]byte{forward, back} {
		if err := json.Unmarshal(data, &moves[i]); err != nil {
			panic(err)
		}
	}
}

type Change struct {
	From, To uint32
	Done     bool
}

// Worker keeps one live address. The receipt stays with the host.
type Worker struct {
	position uint32
	count    int
	Changes  [2]Change
}

func (w *Worker) Step(h *Host) (n uint64, answer, done bool, err error) {
	if w.count == 1 {
		code := Revised{position: w.position}
		n, answer, done, err = code.Step(h)
		w.position = code.position
	} else {
		code := Send{position: w.position}
		n, answer, done, err = code.Step(h)
		w.position = code.position
	}
	if err == urex.ErrWouldBlock && w.count < len(moves) {
		// The first blocked release precedes handoff. The next comes from
		// the successor while the owner still holds the last native target.
		if dst := moves[w.count][w.position]; dst != nil {
			if s, ok := h.receipt.Observe(); ok && !s.Released {
				w.Changes[w.count] = Change{w.position, *dst, s.Done}
				w.position = *dst
				w.count++
			}
		}
	}
	return
}
