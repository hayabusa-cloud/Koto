// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

// Explore every prefix of a fixed number of turns independently of the
// linker. Each coordinate counts one player's committed bits. Count pending
// bits directly so the search needs neither endpoint trees nor queue storage.
func relayCuts(slots [3]int, rounds int) (finished, stuck bool) {
	sent := func(p int) int { return 2*(p/4) + min(2, p%4) }
	received := func(p int) int { return p - sent(p) }
	seen := make(map[[3]int]bool)
	var visit func([3]int)
	visit = func(p [3]int) {
		if seen[p] {
			return
		}
		seen[p] = true
		if p == [3]int{4 * rounds, 4 * rounds, 4 * rounds} {
			finished = true
			return
		}
		moved := false
		for i, at := range p {
			if at == 4*rounds {
				continue
			}
			if at%4 < 2 {
				if sent(at)-received(p[(i+1)%3]) == slots[i] {
					continue
				}
			} else if sent(p[(i+2)%3]) == received(at) {
				continue
			}
			moved = true
			next := p
			next[i]++
			visit(next)
		}
		if !moved {
			stuck = true
		}
	}
	visit([3]int{})
	return
}

func TestRecurringFIFO(t *testing.T) {
	path := "../../examples/relay/relay.json"
	if _, _, err := link.PrepareRecurring(path); err == nil || !strings.Contains(err.Error(), "cannot rendezvous") {
		t.Fatalf("synchronous relay should stall: %v", err)
	}
	uniform, proof, err := link.PrepareRecurringFIFO(path)
	if err != nil {
		t.Fatal(err)
	}
	if uniform.Minimum != 2 || len(uniform.Turns) != 12 {
		t.Fatalf("unexpected bit schedule: %+v", uniform)
	}
	all, directed, err := link.PrepareRecurringPlacements(t.Context(), path)
	if err != nil {
		t.Fatal(err)
	}
	if len(all.Allocations) != 3 || len(all.Schedules) != 3 {
		t.Fatalf("missing plans: %+v", all)
	}
	for _, schedule := range append(all.Schedules, uniform.Turns) {
		if len(schedule) != 12 {
			t.Fatalf("incomplete schedule: %v", schedule)
		}
		for _, turn := range schedule {
			if turn.Value != nil || turn.Peer == "" {
				t.Fatalf("expected a route without a fixed payload: %v", turn)
			}
		}
	}
	for a := range 4 {
		for b := range 4 {
			for c := range 4 {
				slots := [3]int{a, b, c}
				admitted := slices.ContainsFunc(all.Allocations, func(p []int) bool {
					return p[0] <= a && p[1] <= b && p[2] <= c
				})
				for rounds := 1; rounds <= 3; rounds++ {
					finished, stuck := relayCuts(slots, rounds)
					if finished != admitted || stuck == admitted {
						t.Fatalf("slots %v, %d rounds: finished=%t stuck=%t admitted=%t", slots, rounds, finished, stuck, admitted)
					}
				}
			}
		}
	}
	baton, err := os.ReadFile("../../examples/relay/testdata/Baton.lean")
	if err != nil {
		t.Fatal(err)
	}
	replayFIFO(t, proof+strings.TrimPrefix(directed, "import Proof\n")+
		strings.TrimPrefix(string(baton), "import Directed\n"))
	for _, change := range [][2]string{
		{".send 0 1 .unit", ".send 0 2 .unit"},
		{"def minimum : Nat := 2", "def minimum : Nat := 1"},
		{"(true, 1), (true, 1)", "(true, 1), (false, 1)"},
	} {
		bad := strings.Replace(proof, change[0], change[1], 1)
		if bad == proof {
			t.Fatal("missing certificate field", change[0])
		}
		if _, err := verify.Check(t.Context(), bad); err == nil || !strings.Contains(err.Error(), "error") {
			t.Fatalf("Lean should reject %q: %v", change[1], err)
		}
	}
}

func TestRecurringFIFOBoundary(t *testing.T) {
	dir := t.TempDir()
	write := func(name, data string) string {
		t.Helper()
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		return p
	}
	path := write("link.json", `{"format":"koto/link/1","roles":[{"name":"a","source":"a.koto","peers":["b","b"]},{"name":"b","source":"b.koto","peers":["a","a"]}]}`)
	const fields = "type Pair = (x: Bool, y: Bool); "
	const wait = "session ?Pair.!Pair.repeat; start P(); state P() { recv Pair as p; send p; become P(); }"
	write("a.koto", "role A { "+fields+wait+" }")
	write("b.koto", "role B { "+fields+wait+" }")
	if _, _, err := link.PrepareRecurringFIFO(path); err == nil || !strings.Contains(err.Error(), "no enabled") {
		t.Fatalf("receiving first must block at every capacity: %v", err)
	}
	none, proof, err := link.PrepareRecurringPlacements(t.Context(), path)
	if err != nil || len(none.Allocations) != 0 || len(none.Schedules) != 0 || len(none.Requirements) != 1 || len(none.Requirements[0]) != 0 {
		t.Fatalf("expected a certified empty frontier: %+v %v", none, err)
	}
	replayFIFO(t, proof)
	for _, tc := range []struct{ body, want string }{
		{"type Pair = (y: Bool, x: Bool); " + wait, "messages disagree"},
		{fields + strings.Replace(wait, "become P();", "if p.x { become P(); } else { close; return (); }", 1), "can exit"},
		{fields + "session !Pair.!Pair.repeat; start P(); state P() { send Pair(true,false); send Pair(false,true); become P(); }", "unmatched recurring send"},
		{fields + "session ?Pair.?Pair.repeat; start P(); state P() { recv Pair as x; recv Pair as y; become P(); }", "messages disagree"},
	} {
		write("b.koto", "role B { "+tc.body+" }")
		if _, _, err := link.PrepareRecurringFIFO(path); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("wanted %q, got %v", tc.want, err)
		}
	}
}
