// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package protocol

import "testing"

func TestVoteCursor(t *testing.T) {
	for head := range 256 {
		width := [...]int{1, 2, 4, 8}[head/64]
		for bit := range 2 {
			wire := []byte{byte(head), 0xa6, 0x3c, 0xb7, 0x88, 0x12, 0xc3, 0x7e, 0, 0}
			if width > 1 {
				wire[width-1] = wire[width-1]&^1 | byte(bit)
			}
			wire[width], wire[width+1] = 0x40, 0x0e
			wire = wire[:width+2]
			yes := wire[width-1]&1 != 0
			for cut := range width {
				prefix := (VoteCursor{}).Step(nil, wire[:cut])
				if prefix.Ready || prefix.Used != cut {
					t.Fatalf("early return at %x | %x", wire[:cut], wire[cut:])
				}
				for end := cut; end <= len(wire); end++ {
					for split := cut; split <= end; split++ {
						step := prefix.Next.Step(wire[cut:split], wire[split:end])
						if step.Used != min(end, width)-cut || step.Ready != (end >= width) {
							t.Fatalf("wrong advance for %x cut=%d split=%d end=%d: %+v", wire, cut, split, end, step)
						}
						if !step.Ready {
							step = step.Next.Step(nil, wire[end:])
							if step.Used != width-end {
								t.Fatalf("successor consumed %d bytes, want %d", step.Used, width-end)
							}
						}
						if !step.Ready || step.Yes != yes || step.Next != (VoteCursor{}) {
							t.Fatalf("wrong vote for %x at %d: %+v", wire, cut, step)
						}
					}
				}
			}
		}
	}
}

func TestVoteCursorAllocations(t *testing.T) {
	first, last := []byte{0xc0, 0}, []byte{0, 0, 0, 0, 0, 1, 14}
	allocs := testing.AllocsPerRun(1000, func() {
		pending := (VoteCursor{}).Step(first, last[:2])
		done := pending.Next.Step(last[2:3], last[3:])
		if !done.Ready || !done.Yes || done.Used != 4 {
			t.Fatal(pending, done)
		}
	})
	if allocs != 0 {
		t.Fatalf("split ballot allocated %g times per run", allocs)
	}
}
