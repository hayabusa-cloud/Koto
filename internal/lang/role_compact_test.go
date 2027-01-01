// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"reflect"
	"slices"
	"strings"
	"testing"
)

func TestCompactRecurringObservations(t *testing.T) {
	echo := strings.Replace(memoryRole, "send previous", "send bit", 1)
	full := mustRole(t, echo)
	original := slices.Clone(full.Code)
	packed := full.Compact()
	if len(packed.Code) != 3 || packed.EntryCount() != 2 ||
		packed.entries[0].pc != 0 || packed.entries[1].pc != 0 {
		t.Fatalf("entry keys or offers changed: %+v", packed)
	}
	for _, r := range []*Role{full, packed} {
		if got := r.Program.RequiredBindings(r.Code); !slices.Equal(got, []string{"recv.bool", "send.bool"}) {
			t.Fatalf("host bindings for %d instructions: %v", len(r.Code), got)
		}
	}
	if !SameGraph(original, full.Code) || full.entries[1].pc == 0 || packed.Compact() != packed ||
		full.MaxSilent != packed.MaxSilent || full.SilentExample() != packed.SilentExample() {
		t.Fatal("compaction changed the source layout or the silent budget")
	}
	for pc, want := range packed.layout.ids {
		if dst, _, err := full.RoleRelocation(packed, pc); err != nil || dst != want {
			t.Fatalf("handoff at %d: got %d, want %d, error %v", pc, dst, want, err)
		}
	}
	for _, src := range []string{
		memoryRole, // both entries receive, but the next send distinguishes them
		`role Pair {
		  session !Bool.!Bool.repeat;
		  start Emit();
		  state Emit() { send true; send true; become Emit(); }
		}`, // identical wire streams, different slots in a turn
	} {
		r := mustRole(t, src)
		if r.Compact() != r {
			t.Fatalf("merged distinct continuations of %s", r.Name)
		}
	}
	image := EncodeImage(echo, packed.Code)
	got, err := ReadRole("echo.kir", image)
	if err != nil || !SameGraph(got.Code, packed.Code) || got.layout == nil {
		t.Fatalf("compact image replay: %v", err)
	}
	bad := slices.Clone(packed.Code)
	bad[0].No = bad[0].Next
	for _, data := range [][]byte{EncodeImage(echo, bad), EncodeImage(memoryRole, packed.Code)} {
		if _, err := ReadRole("bad.kir", data); err == nil {
			t.Fatal("accepted a changed successor or an incompatible source")
		}
	}
}

func TestCompactServiceCursor(t *testing.T) {
	// All requests give the same reply. A revision can still read the state
	// after the pending reply, so those two sends must keep different addresses.
	const src = `role Lamp {
	  type Response = (lit: Bool, next: Bool);
	  fn turn(on: Bool, press: Bool): Response = Response(true, press);
	  serve(false, turn) { law light(old, x, r) = r.lit; }
	}`
	for _, test := range []struct {
		src  string
		size int
	}{{src, 4}, {gateService, 9}} {
		full := mustRole(t, test.src)
		packed := full.Compact()
		if len(packed.Code) != test.size {
			t.Fatalf("%s has %d instructions, want %d", full.Name, len(packed.Code), test.size)
		}
		old, next := full.serviceLabels(), packed.serviceLabels()
		for pc, id := range packed.layout.ids {
			if !reflect.DeepEqual(old[pc], next[id]) {
				t.Fatalf("changed service cursor at %d: %+v became %+v", pc, old[pc], next[id])
			}
		}
	}
}
