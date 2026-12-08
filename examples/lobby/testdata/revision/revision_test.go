// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"os"
	"testing"

	"code.hybscloud.com/koto/examples/lobby/referee"
)

func TestRefereeRevision(t *testing.T) {
	const rooms = 32
	for _, tc := range []struct {
		name     string
		switches uint64
	}{{"left-away", rooms}, {"right-away", 0}} {
		t.Run(tc.name, func(t *testing.T) {
			var proof prediction
			if err := readJSON(tc.name+"-link.json", &proof); err != nil {
				t.Fatal(err)
			}
			peers, err := proof.endpoints()
			if err != nil {
				t.Fatal(err)
			}
			network, err := readNetwork(tc.name+".json", peers)
			if err != nil {
				t.Fatal(err)
			}
			before := referee.Switches.Load()
			result, err := run(t.Context(), network, rooms, os.Getenv("KOTO_LOBBY_TRANSPORT"), true, false, peers, nil)
			if err != nil {
				t.Fatal(err)
			}
			switches := referee.Switches.Load() - before
			if result != (stats{Participants: 15 * rooms, Messages: 28 * rooms, Handoffs: 6 * rooms}) || switches != tc.switches {
				t.Fatalf("got %+v and %d revisions, expected %d revisions", result, switches, tc.switches)
			}
			t.Logf("%d participants, %d messages, %d table handoffs, %d referee revisions", result.Participants, result.Messages, result.Handoffs, switches)
		})
	}
}
