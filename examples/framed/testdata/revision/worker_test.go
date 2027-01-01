// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed_test

import (
	"testing"

	"code.hybscloud.com/koto/examples/framed"
)

func TestFramedRevision(t *testing.T) {
	for _, tc := range []struct {
		name string
		stop bool
	}{{"drain", false}, {"stop", true}} {
		t.Run(tc.name, func(t *testing.T) {
			w := new(framed.Worker)
			runSend(t, w, tc.stop)
			want := [2]framed.Change{{From: 2, To: 1}, {From: 1, To: 2, Done: tc.stop}}
			if w.Changes != want {
				t.Fatalf("changes before settlement: got %+v, want %+v", w.Changes, want)
			}
			t.Logf("changes before settlement: %+v", w.Changes)
		})
	}
}
