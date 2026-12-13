// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package relay

import (
	"encoding/json"
	"os"
	"slices"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/tempo"
)

// Each role sees its own instructions. The worker owns the shared capacity.
type admission struct {
	Slots, Threshold int
	Remaining        *int
	Depth            [3]int
	Roles            [3]struct {
		Paused bool
		Phase  int
		Steps  []struct {
			Route    int
			Send     bool
			Withhold []int
		}
	}
}

// One worker owns the queues. This copyable count only observes their
// committed depth changes. The first bit always uses the lane's own slot.
type spares int
type depthChange struct{ before, after int }

var _ tempo.Residual[spares, depthChange, bool] = spares(0)

func (s spares) Observe() bool { return s > 0 }
func (s spares) Step(c depthChange) spares {
	return s + spares(max(1, c.before)-max(1, c.after))
}

func (s spares) ready(send bool, depth int) bool {
	if send {
		return depth == 0 || s.Observe()
	}
	return depth != 0
}

// The worker reserves any extra slot after checking permission.
// A successful Step advances the selected role by exactly one bit.
func (s spares) transfer(t *testing.T, step func(*Host) (uint64, bool, error), q *lane, send bool) spares {
	t.Helper()
	d := q.depth()
	if send {
		q.width = d + 1
	}
	n, done, err := step(&Host{in: q, out: q})
	if n != 1 || done || err != nil {
		t.Fatalf("commits=%d done=%t err=%v", n, done, err)
	}
	q.width = max(1, q.depth())
	return s.Step(depthChange{d, q.depth()})
}

func (a *admission) free() spares {
	room := a.Slots
	for _, d := range a.Depth {
		room -= max(1, d)
	}
	return spares(room)
}

func loadAdmission(t *testing.T, name string, threshold int) admission {
	t.Helper()
	data, err := os.ReadFile(name + "-policy.json")
	if err != nil {
		t.Fatal(err)
	}
	var result struct {
		Format       string
		Participants [3]struct{ Name string }
		Plan         admission
	}
	if err = json.Unmarshal(data, &result); err != nil {
		t.Fatal(err)
	}
	for i, want := range [...]string{"Ada", "Bo", "Cy"} {
		if result.Participants[i].Name != want {
			t.Fatal("unexpected role order", name)
		}
	}
	a := result.Plan
	if result.Format != "koto/pool-local/1" || a.Threshold != threshold || a.Slots != 4 {
		t.Fatal("unexpected policy", name)
	}
	if name == "pause" && (a.Remaining == nil || *a.Remaining != 6) ||
		name == "play" && (a.Remaining != nil || a.Depth != [3]int{2, 1, 1}) {
		t.Fatal("unexpected cut", name)
	}
	return a
}

func TestGates(t *testing.T) {
	pause, play := loadAdmission(t, "pause", 1), loadAdmission(t, "play", 0)
	var ada Scout
	var bo Echo
	var cy Judge
	step := [...]func(*Host) (uint64, bool, error){ada.Step, bo.Step, cy.Step}
	lanes := [...]*lane{route(1), route(1), route(1)}
	var counts [3]int
	withheld, pending := 0, 0
	free := pause.free()
	install := func(a *admission) {
		if free != a.free() {
			t.Fatalf("worker has %d spare slots, plan requires %d", free, a.free())
		}
		for i, role := range a.Roles {
			if role.Phase != counts[i]%len(role.Steps) {
				t.Fatalf("actor %d is out of phase", i)
			}
		}
		for r, q := range lanes {
			if q.depth() != a.Depth[r] {
				t.Fatalf("route %d has %d pending bits, want %d", r, q.depth(), a.Depth[r])
			}
		}
	}
	commit := func(a *admission, i int) bool {
		role := a.Roles[i]
		if role.Paused {
			return false
		}
		at := counts[i]
		op := role.Steps[at%len(role.Steps)]
		r, send := op.Route, op.Send
		q := lanes[r]
		d := q.depth()
		if !free.ready(send, d) {
			return false
		}
		if slices.Contains(op.Withhold, min(a.Threshold, d)) {
			withheld++
			return false
		}
		host := Host{in: q, out: q}
		if send && d > 0 {
			// Exercise a pending poll at the old width before the worker
			// lends a spare. The retry must commit the same bit.
			n, done, err := step[i](&host)
			if !iox.IsWouldBlock(err) || done || n != 0 || q.depth() != d {
				t.Fatalf("expected a pending send on route %d at %d", r, at)
			}
			pending++
			q.width = d + 1
		}
		n, done, err := step[i](&host)
		after := q.depth()
		q.width = max(1, after)
		if err != nil || done || n != 1 {
			t.Fatalf("actor %d at %d made %d commits, done=%t err=%v", i, at, n, done, err)
		}
		free = free.Step(depthChange{d, after})
		seen := q.history.Observe().Right
		if send {
			seen = q.history.Observe().Left
		}
		// Ada alternates left and right. Bo announces the previous gate.
		left := at/2%2 == 0
		if r == 2 {
			left = !left
		}
		if seen.bits != at/2+1 || seen.last != left {
			t.Fatalf("wrong gate on route %d at %d: %+v", r, at, seen)
		}
		counts[i]++
		return true
	}
	const cycles = 300
	for c := range cycles {
		install(&pause)
		// Offer Bo the next move first. A greedy second echo would stop
		// the game after five commits. Withhold it while Cy is away.
		for k, want := range [...]int{1, 0, 0, 1, 0, 0} {
			next := 0
			if commit(&pause, 1) {
				next = 1
			} else if !commit(&pause, 0) {
				t.Fatalf("stalled after %d commits", k)
			}
			if next != want {
				t.Fatalf("wrong actor after %d commits", k)
			}
		}
		if commit(&pause, 0) || commit(&pause, 1) || commit(&pause, 2) {
			t.Fatal("exceeded certified horizon")
		}
		// Replace only the policy. All pending bits and all machines survive.
		install(&play)
		end := 4 * (c + 1)
		for counts[1] != end || counts[2] != end {
			if counts[2] < end && commit(&play, 2) {
				continue
			}
			if counts[1] < end && commit(&play, 1) {
				continue
			}
			t.Fatal("stalled after resuming", counts)
		}
		for _, q := range lanes {
			if q.depth() != 0 {
				t.Fatal("outstanding gate at next pause")
			}
		}
	}
	if withheld != cycles || pending != cycles || free != pause.free() {
		t.Fatalf("withheld=%d pending=%d free=%d", withheld, pending, free)
	}
	t.Logf("committed=%v pauses=%d withheld=%d pending=%d", counts, cycles, withheld, pending)
}
