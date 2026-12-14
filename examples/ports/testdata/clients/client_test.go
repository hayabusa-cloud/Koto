// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package koto

import "testing"

func TestOffers(t *testing.T) {
	for rank := range uint32(7) {
		var c Endpoint
		expected := []uint32{0, 0, 0, 1, 1, 2, 2}[rank]
		for i, offer := range []uint32{2, 7, 1, 3, 4, 0} {
			if c.KotoPosition() != uint32(i) || c.KotoOffer() != offer ||
				c.KotoSlot() != []uint32{0, 1, 1, 0, 1, 0}[i] || c.KotoSize() != []uint32{7, 0, 3, 0, 0, 3}[i] ||
				c.KotoValue() != []uint32{0, 0, expected, 0, 0, expected}[i] {
				t.Fatal(rank, i)
			}
			if (c.KotoCommit(rank) == 1) != (i < 5) {
				t.Fatal(i)
			}
		}
	}
	var c Endpoint
	if c.KotoCommit(7) != 0 || c.KotoCommit(1) != 0 || c.KotoPosition() != ^uint32(0) {
		t.Fatal("accepted invalid rank")
	}
}
