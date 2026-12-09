// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package protocol_test

import (
	"testing"

	"code.hybscloud.com/koto/examples/protocol"
)

func TestVoteEndAtEveryCredit(t *testing.T) {
	if _, ok := (protocol.VoteCursor{}).Step(nil, nil).EndAt(17); ok {
		t.Fatal("empty first grant yielded a receipt")
	}
	for head := range 256 {
		width := [...]int{1, 2, 4, 8}[head/64]
		wire := []byte{byte(head), 0, 0, 0, 0, 0, 0, 0, 0}
		wire[width] = 14
		for bit := range 2 {
			if width > 1 {
				wire[width-1] = byte(bit)
			}
			yes := wire[width-1]&1 != 0
			for _, base := range []uint64{0, 9, 1<<62 - 18, ^uint64(0) - 17} {
				for phase := range uint64(9) {
					start := base + phase
					for grant := 1; grant <= width+1; grant++ {
						first := (protocol.VoteCursor{}).Step(wire[:1], wire[1:grant])
						end, ok := first.EndAt(start)
						if !ok {
							t.Fatal("missing receipt after reading the header")
						}
						for cut := 0; cut <= width; cut++ {
							at := start + uint64(cut)
							if left := end.Remaining(at); left != width-cut {
								t.Fatalf("remaining at %d/%d, head %x: %d", cut, width, head, left)
							}
							cursor, active := end.Cursor(at)
							if active != (cut < width) {
								t.Fatalf("wrong completion at %d/%d", cut, width)
							}
							if active {
								step := cursor.Step(nil, wire[cut:width+1])
								if !step.Ready || step.Yes != yes || step.Used != width-cut {
									t.Fatalf("wrong resumed ballot at %d/%d: %+v", cut, width, step)
								}
								again, ok := step.EndAt(at)
								if !ok || again != end {
									t.Fatalf("receipt changed at %d/%d", cut, width)
								}
							}
						}
					}
				}
			}
		}
	}
}
