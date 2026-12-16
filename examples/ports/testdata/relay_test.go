// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package ports

import (
	"testing"
	"unsafe"

	"code.hybscloud.com/koto/custody"
)

func TestRelay(t *testing.T) {
	if unsafe.Sizeof(Relay{}) != 3*unsafe.Sizeof(uint32(0)) {
		t.Fatal("expected a position and two live operands")
	}
	for bits := range uint32(16) {
		h := &RelayHost{turns: [4]uint32{bits >> 3, bits >> 2 & 1, bits >> 1 & 1, bits & 1}}
		w := custody.Start[Relay](h)
		for i := range 14 {
			old := w
			var ok bool
			if w, ok = w.Move(h); !ok {
				t.Fatal("move", i)
			}
			if _, _, _, err := old.Step(); err != custody.ErrWorker {
				t.Fatal("old worker polled the host", i)
			}
			n, v, done, err := w.Step()
			if h.calls != i+1 || n != uint64(i%2+1) || done != (i == 13) ||
				i%2 == 0 && err != partial || i%2 != 0 && err != nil || done && v != bits&1 {
				t.Fatal(bits, i, n, v, done, err, h.calls)
			}
		}
		a, b := h.turns[0]*2+h.turns[2], bits&3
		if h.read != 4 || h.sent != 4 || h.pairs != [4]uint32{a, a, b, b} {
			t.Fatal(bits, h)
		}
	}
}

func TestDiscardedReceive(t *testing.T) {
	h := &RelayHost{turns: [4]uint32{1, 2, 0, 1}}
	var m Relay
	for range 3 {
		m.Step(h)
	}
	for range 2 {
		_, _, done, err := m.Step(h)
		if done || err != (RelayInvalid{}) || h.calls != 4 {
			t.Fatal("invalid practice rank must stop polling", done, err, h.calls)
		}
	}
}
