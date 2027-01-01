// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gate

import (
	"testing"

	"code.hybscloud.com/tempo"
)

func TestVisitSnapshot(t *testing.T) {
	// A visit observes the room before any later join, leave or window change.
	closed := tempo.Both(membership(false), window(false))
	member := tempo.Both(membership(true), window(false))
	guest := tempo.Both(membership(false), window(true))
	admit := tempo.Both(membership(true), window(true))
	if NewRoom() != closed {
		t.Fatal("a new room must start closed with the player outside the party")
	}
	for _, tc := range []struct {
		room                     Room
		allowed                  bool
		join, leave, open, close Room
	}{
		{closed, false, member, closed, guest, closed},
		{member, false, member, closed, admit, member},
		{guest, false, admit, guest, guest, closed},
		{admit, true, admit, guest, admit, member},
	} {
		for _, found := range []bool{false, true} {
			want := Visit{foundKey: found, mayEnter: tc.allowed}
			if got := NewVisit(tc.room, found); got != want {
				t.Errorf("room %+v, found=%t: visit %+v, want %+v", tc.room, found, got, want)
			}
		}
		for event, want := range [...]Room{
			JoinParty: tc.join, LeaveParty: tc.leave, OpenWindow: tc.open, CloseWindow: tc.close,
		} {
			if got := tc.room.Step(Event(event)); got != want {
				t.Errorf("room %+v, event %d: next %+v, want %+v", tc.room, event, got, want)
			}
		}
	}
}
