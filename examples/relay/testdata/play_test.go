// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package relay

import (
	"encoding/json"
	"os"
	"testing"

	"code.hybscloud.com/iox"
)

func TestRelay(t *testing.T) {
	data, err := os.ReadFile("plans.json")
	if err != nil {
		t.Fatal(err)
	}
	var plans struct {
		Routes []struct{ Sender, Recipient string }
		Widths [][3]int `json:"minimal_allocations"`
	}
	if err := json.Unmarshal(data, &plans); err != nil {
		t.Fatal(err)
	}
	names := [...]string{"Ada", "Bo", "Cy"}
	if len(plans.Widths) != 3 || len(plans.Routes) != 3 {
		t.Fatal("expected three layouts of three routes")
	}
	for i, r := range plans.Routes {
		if r.Sender != names[i] || r.Recipient != names[(i+1)%3] {
			t.Fatal(r)
		}
	}
	for _, slots := range plans.Widths {
		play(t, slots)
	}
	play(t, [3]int{1, 1, 1})
}

func play(t *testing.T, slots [3]int) {
	const turns = 300
	lanes := [3]*lane{route(slots[0]), route(slots[1]), route(slots[2])}
	var ada Anchor
	var bo, cy Runner
	steps := [...]func(*Host) (uint64, bool, error){ada.Step, bo.Step, cy.Step}
	var pos [3]int
	blocked := 0
	for {
		progress := false
		for i, step := range steps {
			at := pos[i]
			if at == 4*turns {
				continue
			}
			prev := (i + 2) % 3
			host := Host{lanes[prev], lanes[i]}
			send := at%4 < 2
			wait := host.in.depth() == 0
			if send {
				wait = host.out.depth() == slots[i]
			}
			n, done, err := step(&host)
			if wait && iox.IsWouldBlock(err) && n == 0 && !done {
				blocked++
				continue
			}
			if err != nil || wait || done || n != 1 {
				t.Fatalf("role %d at %d: progress=%d done=%t err=%v wait=%t", i, at, n, done, err, wait)
			}
			from, seen := prev, host.in.history.Observe().Right
			if send {
				from, seen = i, host.out.history.Observe().Left
			}
			turn := at / 4
			bit := from == turn%3 && (at%2 == 0 || turn/3%2 == 1)
			if seen.bits != 2*turn+at%2+1 || seen.last != bit {
				t.Fatalf("role %d at %d: observed %+v, expected %t", i, at, seen, bit)
			}
			pos[i]++
			progress = true
		}
		if !progress {
			break
		}
	}
	t.Logf("slots=%v committed=%v pending polls=%d", slots, pos, blocked)
	if slots == [3]int{1, 1, 1} {
		if pos != [3]int{1, 1, 1} || blocked != 3 {
			t.Fatal("missing stall")
		}
		return
	}
	for i, q := range lanes {
		if pos[i] != 4*turns || q.depth() != 0 {
			t.Fatal("unfinished relay")
		}
	}
}
