// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package koto

import (
	"testing"
	"unsafe"
)

func TestOverlappingPairs(t *testing.T) {
	if unsafe.Sizeof(Endpoint{}) != 12 {
		t.Fatal("expected a position and two registers")
	}
	for x := range uint32(16) {
		var c Endpoint
		first, practice, middle, last := x>>3, x>>2&1, x>>1&1, x&1
		values := []uint32{0, 0, 0, first*2 + middle, 0, middle*2 + last, 0}
		for i, v := range []uint32{first, practice, middle, 0, last, 0, 0} {
			if c.KotoValue() != values[i] || c.KotoCommit(v) != 1 {
				t.Fatal(x, i)
			}
		}
		if c.KotoOffer() != 0 || c.KotoValue() != x&1 {
			t.Fatal("wrong last turn", x)
		}
	}
}
