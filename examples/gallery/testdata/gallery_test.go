// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"slices"
	"sync"
	"sync/atomic"
	"testing"

	"code.hybscloud.com/koto/examples/lobby/ready"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/tempo"
)

type visitor struct {
	ID         string
	Generation uint64
	Vacant     bool
}

type plan struct {
	WaitFor []change `json:"wait_for"`
	Hold    []change `json:"hold"`
}

type batch struct{ Handoff []change }

type route struct {
	Withdrawal   change
	Publications []change
}

type rollout struct {
	Format          string   `json:"format"`
	Plan            string   `json:"plan_sha256"`
	Events          []change `json:"events"`
	Plans           []plan   `json:"plans"`
	Commits         []change `json:"commits"`
	SnapshotSources []change `json:"snapshot_sources,omitempty"`
}

type decision struct {
	Digest string `json:"policy_sha256"`
	Proof  struct {
		Certificate string `json:"certificate_sha256"`
	}
	Handoff plan
	Applied *struct {
		Log     string `json:"log_sha256"`
		Rollout struct {
			Compatible bool
			Routes     []route
			Receipts   receiptTable
			Guard      struct {
				Hold       []change
				WaitForAny [][]change `json:"wait_for_any"`
			}
		}
	}
	Participants []struct {
		Name   string
		Source string `json:"source_sha256"`
	}
	Policy  struct{ Forced bool }
	Current struct {
		Forced bool
		Roster []visitor
	}
}

type change struct {
	Op         string `json:"op"`
	ID         string `json:"id"`
	Generation uint64 `json:"generation"`
	Kind       string `json:"kind,omitempty"`
}

// The table is fixed for one batch. The only changing state is one
// bit per withdrawal. The residual owns no sessions.
type waiting struct {
	need    []change
	masks   []uint64
	missing uint64
}

var _ tempo.Residual[waiting, change, bool] = waiting{}

func newWaiting(t *testing.T, alternatives ...[]change) waiting {
	t.Helper()
	var table []change
	for _, clause := range alternatives {
		for _, e := range clause {
			if !slices.Contains(table, e) {
				table = append(table, e)
			}
		}
	}
	return withTable(t, table, alternatives)
}

func withTable(t *testing.T, table []change, alternatives [][]change) waiting {
	t.Helper()
	if len(table) > 64 {
		t.Fatal("the gallery uses one word for at most 64 distinct withdrawals")
	}
	w := waiting{need: table}.fresh()
	for _, clause := range alternatives {
		var mask uint64
		for _, e := range clause {
			i := slices.Index(table, e)
			if i < 0 {
				t.Fatal("no route for a required withdrawal", e)
			}
			mask |= 1 << i
		}
		w.masks = append(w.masks, mask)
	}
	return w
}

// Select Cy's incoming routes once. A plan that does not hold Cy
// permits publication immediately, even when it waits elsewhere.
func publisher(t *testing.T, routes []route, mixed rollout, z change) waiting {
	t.Helper()
	var table []change
	for _, row := range routes {
		if slices.Contains(row.Publications, z) {
			table = append(table, row.Withdrawal)
		}
	}
	clauses := make([][]change, len(mixed.Plans))
	for i, g := range mixed.Plans {
		if slices.Contains(g.Hold, z) {
			for _, u := range g.WaitFor {
				if !slices.Contains(mixed.Events, u) && !slices.Contains(mixed.Commits, u) {
					clauses[i] = append(clauses[i], u)
				}
			}
		}
	}
	return withTable(t, table, clauses)
}

func (w waiting) fresh() waiting {
	w.missing = ^(^uint64(0) << len(w.need))
	return w
}

func (w waiting) permits(i int) bool {
	return w.missing&w.masks[i] == 0
}

// Both observers use the same table. A cleared bit on either side
// records the withdrawal, even if the snapshot arrives last.
func (w waiting) merge(snapshot uint64) waiting {
	w.missing &= snapshot
	return w
}

func (w waiting) Observe() bool {
	for i := range w.masks {
		if w.permits(i) {
			return true
		}
	}
	return false
}

func (w waiting) Step(e change) waiting {
	if i := slices.Index(w.need, e); i >= 0 {
		w.missing &^= 1 << i
	}
	return w
}

func departures() []change {
	need := make([]change, 64)
	for i := range need {
		need[i] = change{Op: "leave", ID: fmt.Sprintf("guest-%d", i), Generation: 2}
	}
	return need
}

func TestWithdrawalNotices(t *testing.T) {
	if !newWaiting(t, nil).Observe() {
		t.Fatal("an empty plan must be ready")
	}
	need := departures()
	fresh := newWaiting(t, need)
	w := fresh
	for i := range need {
		e := need[(i*17)%len(need)]
		stale := e
		stale.Generation--
		w = w.Step(stale)
		if w.Observe() {
			t.Fatal("a stale report opened the barrier")
		}
		w = w.Step(e).Step(e)
		if w.Observe() != (i == len(need)-1) {
			t.Fatalf("incorrect readiness after %d withdrawals", i+1)
		}
	}
	if fresh.missing != ^uint64(0) {
		t.Fatal("the original residual changed")
	}
	if n := testing.AllocsPerRun(1000, func() {
		w = fresh
		for _, e := range need {
			w = w.Step(e)
		}
	}); n != 0 || !w.Observe() {
		t.Fatalf("64 reports took %g allocations, missing %x", n, w.missing)
	}
	// Two clauses share one withdrawal. Half of each clause cannot
	// authorize a publication. The common notice completes either.
	either := newWaiting(t, need[:2], need[1:3])
	if n := testing.AllocsPerRun(1000, func() {
		w = either.Step(need[0]).Step(need[2])
		if w.Observe() || !w.Step(need[1]).Observe() || !either.Step(need[2]).Step(need[1]).Observe() {
			t.Fatal("incorrect release for overlapping alternatives")
		}
	}); n != 0 || len(either.need) != 3 {
		t.Fatalf("overlap used %d notices and %g allocations", len(either.need), n)
	}
}

// Each of the two departures may occur at local position 0, 1, 2 or
// be absent. The snapshot stops before cut, live delivery starts at start.
func TestNoticeTransfer(t *testing.T) {
	d := readJSON[decision](t, "rollout.json", "")
	mixed := readJSON[rollout](t, "proposal.json", d.Applied.Log)
	base := publisher(t, d.Applied.Rollout.Routes, mixed, d.Handoff.Hold[0])
	if len(base.need) != 2 || len(base.masks) != 2 {
		t.Fatal("expected two independent withdrawals for Cy")
	}
	var covered, gaps int
	for a := range 9 {
		start := [2]int{a % 3, a / 3}
		var keep uint64
		states := 1
		for i, s := range start {
			if s > 0 {
				keep |= 1 << i
				states *= 2
			}
		}
		for c := range 9 {
			cut := [2]int{c % 3, c / 3}
			complete := start[0] <= cut[0] && start[1] <= cut[1]
			exact := true
			messages := make(map[uint64]bool)
			for h := range 16 {
				old, live := base, base
				var visible []change
				for i, pos := range [2]int{h % 4, h / 4} {
					if pos == 3 {
						continue
					}
					u := base.need[i]
					visible = append(visible, u)
					if pos < cut[i] {
						old = old.Step(u)
					}
					if pos >= start[i] {
						live = live.Step(u)
					}
				}
				// Leave every bit covered from position zero unset in
				// the report set, hence still missing in the snapshot.
				msg := old.missing | (base.missing &^ keep)
				messages[msg] = true
				moved := live.merge(msg).merge(msg)
				for i, g := range mixed.Plans {
					want := !slices.ContainsFunc(g.WaitFor, func(u change) bool { return !slices.Contains(visible, u) })
					if got := moved.permits(i); got != want {
						if got || complete {
							t.Fatalf("start %v cut %v visible %v plan %d: got %t", start, cut, visible, i, got)
						}
						exact = false
					}
				}
			}
			if exact != complete || complete && len(messages) != states {
				t.Fatalf("start %v cut %v: exact %t, %d messages", start, cut, exact, len(messages))
			}
			if complete {
				covered++
			} else {
				gaps++
			}
		}
	}
	if n := testing.AllocsPerRun(1000, func() {
		old := base.Step(base.need[0])
		live := base.Step(base.need[1])
		moved := live.merge(old.missing)
		if !moved.permits(0) || !moved.permits(1) {
			t.Fatal("the two observers must cover both departures")
		}
	}); n != 0 {
		t.Fatalf("transfer took %g allocations", n)
	}
	t.Logf("%d complete transfers, %d gaps, 16 histories each", covered, gaps)
}

func readJSON[T any](t *testing.T, path, digest string) T {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if digest != "" && fmt.Sprintf("%x", sha256.Sum256(raw)) != digest {
		t.Fatal("different input", path)
	}
	var data T
	if err := json.Unmarshal(raw, &data); err != nil {
		t.Fatal(err)
	}
	return data
}

func saveLog(t *testing.T, path string, log any) {
	t.Helper()
	raw, err := json.Marshal(log)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, raw, 0600); err != nil {
		t.Fatal(err)
	}
}

// Propose a second way to admit Cy while the original rule is still live.
func TestPropose(t *testing.T) {
	d := readJSON[decision](t, "handoff.json", "")
	for _, e := range readJSON[batch](t, "batch.json", d.Digest).Handoff {
		if e.Op == "leave" && !slices.Contains(d.Handoff.WaitFor, e) {
			proposal := rollout{
				Format: "koto/rollout/1", Plan: d.Proof.Certificate, Events: []change{},
				Plans:   []plan{d.Handoff, {WaitFor: []change{e}, Hold: d.Handoff.Hold}},
				Commits: []change{},
			}
			saveLog(t, "proposal.json", proposal)
			proposal.Plans[1].WaitFor = append(proposal.Plans[1].WaitFor, d.Handoff.WaitFor...)
			saveLog(t, "strict.json", proposal)
			return
		}
	}
	t.Fatal("expected a second departure")
}

// This gallery withdraws whole pairs. Try Cy first after every change.
// Start a round on each distinct roster the host actually installs.
func changeGallery(t *testing.T, d decision, clients []visitor, start func([]visitor)) {
	t.Helper()
	pending := readJSON[batch](t, "batch.json", d.Digest).Handoff
	held := d.Handoff.Hold
	if len(d.Handoff.WaitFor) != 1 || len(held) != 1 || held[0].ID != "Cy" {
		t.Fatal("expected one wait for Cy")
	}
	w := newWaiting(t, d.Handoff.WaitFor)
	active := 0
	var pooled waiting
	var mixed rollout
	if a := d.Applied; a != nil {
		mixed = readJSON[rollout](t, "proposal.json", a.Log)
		guard := a.Rollout.Guard
		if !a.Rollout.Compatible || !slices.Equal(guard.Hold, held) || len(guard.WaitForAny) != 2 {
			t.Fatal("expected two ways to admit Cy")
		}
		pooled = newWaiting(t, guard.WaitForAny...)
		w = publisher(t, a.Rollout.Routes, mixed, held[0])
		// Let the other departure happen first. Cy must wait for
		// that notice and then enter before the original wait is met.
		pending = []change{held[0], mixed.Plans[1].WaitFor[0], d.Handoff.WaitFor[0]}
	}
	stale := w.need[0]
	stale.Generation++
	if w.Step(stale).Observe() {
		t.Fatal("another generation released Cy")
	}
	p := newPublication(w)
	// Record installations in visibility order. A notice alone does
	// not change the roster, and the proposal need not be in this order.
	applied := struct {
		Format string   `json:"format"`
		Plan   string   `json:"plan_sha256"`
		Events []change `json:"events"`
	}{Format: "koto/applied/1", Plan: d.Proof.Certificate}
	for len(pending) > 0 {
		i := slices.IndexFunc(pending, func(e change) bool { return !slices.Contains(held, e) || p.current.permits(active) })
		if i < 0 {
			t.Fatal("no enabled change")
		}
		e := pending[i]
		v := visitor{ID: e.ID, Generation: e.Generation}
		switch e.Op {
		case "leave":
			pos := slices.Index(clients, v)
			if pos < 0 {
				t.Fatal("missing visitor", v)
			}
			clients = slices.Delete(clients, pos, pos+1)
		case "join":
			if !p.publish(p.current, active) {
				t.Fatal("no permission to publish", v)
			}
			clients = append(clients, v)
		default:
			t.Fatal("unexpected gallery change", e)
		}
		applied.Events = append(applied.Events, e)
		p.record(e)
		if d.Applied != nil && len(applied.Events) == 1 {
			moveObserver(t, &p, e)
			active = 1
		} else if p.current != nil {
			*p.current = p.current.Step(e)
		}
		if d.Applied != nil {
			pooled = pooled.Step(e)
			if p.current != nil && p.current.permits(active) != pooled.Observe() {
				t.Fatal("the selected plan disagrees with the expected opening in this schedule")
			}
		}
		pending = slices.Delete(pending, i, i+1)
		t.Logf("%s %s at generation %d, now %v", e.Op, e.ID, e.Generation, clients)
		start(clients)
	}
	if d.Applied != nil {
		if applied.Events[0] != mixed.Plans[1].WaitFor[0] || applied.Events[1] != held[0] {
			t.Fatal("expected Cy immediately after the alternate departure")
		}
		mixed.Commits = applied.Events
		saveLog(t, "mixed.json", mixed)
	} else {
		saveLog(t, "applied.json", applied)
	}
}

type record struct {
	Role   string `json:"role"`
	Source string `json:"source_sha256"`
	Result bool   `json:"result"`
	wire.CallLog
}

type machine interface {
	Step(*wire.Port) (uint64, bool, bool, error)
}

// Each call owns a distinct machine and port until release. Both directions
// wait for receipts so the matching send and receive windows overlap.
func play(m machine, port *wire.Port, log *record, clock *atomic.Uint64) error {
	port.RecordCalls(&log.CallLog, clock)
	for {
		_, value, done, err := m.Step(port)
		if err != nil {
			return err
		}
		if done {
			if !value || !port.Finished() || port.Committed() != 4 {
				return fmt.Errorf("incomplete exchange for %s", log.Role)
			}
			log.Result = value
			return nil
		}
	}
}

func exchange(ctx context.Context, logs *[2]record) error {
	a, b, err := sessionPair(ctx)
	if err != nil {
		return err
	}
	defer a.Close()
	defer b.Close()
	var clock atomic.Uint64
	port := func(peer wire.StreamPeer) *wire.Port {
		return wire.NewStreams([]wire.StreamPeer{peer, peer})
	}
	left := port(wire.StreamPeer{Name: logs[1].Role, Conn: a, Receipt: true})
	right := port(wire.StreamPeer{Name: logs[0].Role, Conn: b, Receipt: true})
	finished := make(chan error, 1)
	go func() {
		err := play(new(ready.Visitor), left, &logs[0], &clock)
		if err != nil {
			a.Close()
		}
		finished <- err
	}()
	if err := play(new(ready.Guide), right, &logs[1], &clock); err != nil {
		b.Close()
		<-finished
		return err
	}
	return <-finished
}

func TestGallery(t *testing.T) {
	history := struct {
		Format string      `json:"format"`
		Rooms  [][2]record `json:"rooms"`
	}{Format: "koto/calls/1"}
	const galleries = 32
	for _, phase := range []string{"preview", "withdraw", "open", "handoff", "rollout"} {
		d := readJSON[decision](t, phase+".json", "")
		if d.Policy.Forced != (phase == "open") || d.Current.Forced != (phase != "withdraw") {
			t.Fatalf("%s: wrong discovery decision", phase)
		}
		// Freeze the preview. During a handoff, allow only changes
		// covered by the checked batch and its visibility order.
		if !d.Current.Forced {
			t.Logf("%s: the guide is ambiguous, hold the round", phase)
			continue
		}
		var pair [2]record
		for i, role := range []string{"Pip", "Grove"} {
			type receipt struct {
				Source string `json:"source_sha256"`
			}
			path := []string{"ready/visitor.go.json", "ready/guide.go.json"}[i]
			source := readJSON[receipt](t, path, "").Source
			if d.Participants[i].Name != role || d.Participants[i].Source != source {
				t.Fatalf("%s: wrong source for %s", phase, role)
			}
			pair[i] = record{Role: role, Source: source}
		}
		clients := []visitor{{ID: "Pip", Generation: 1}}
		for _, s := range d.Current.Roster {
			if !s.Vacant {
				clients = append(clients, s)
			}
		}
		if phase == "open" && (len(clients) != 2 || d.Current.Roster[0] != (visitor{"Bo", 2, true})) {
			t.Fatalf("expected Aya and the new spare for Bo, got %+v", d.Current.Roster)
		}
		if phase == "preview" && len(clients) != 3 {
			t.Fatal(clients)
		}
		start := func(clients []visitor) {
			var wg sync.WaitGroup
			rooms := make([][2]record, galleries*len(clients))
			for i := range rooms {
				rooms[i] = pair
				wg.Go(func() {
					if err := exchange(t.Context(), &rooms[i]); err != nil {
						t.Errorf("gallery %d, visitor %+v: %v", i/len(clients), clients[i%len(clients)], err)
					}
				})
			}
			wg.Wait()
			history.Rooms = append(history.Rooms, rooms...)
			t.Logf("%s: %d paired visits in %d galleries", phase, len(rooms), galleries)
		}
		if phase == "handoff" || phase == "rollout" {
			changeGallery(t, d, clients, start)
		} else {
			start(clients)
		}
	}
	saveLog(t, "calls.json", history)
}
