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

type decision struct {
	Digest string `json:"policy_sha256"`
	Proof  struct {
		Certificate string `json:"certificate_sha256"`
	}
	Handoff struct {
		WaitFor []change `json:"wait_for"`
		Hold    []change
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
	missing uint64
}

var _ tempo.Residual[waiting, change, bool] = waiting{}

func newWaiting(t *testing.T, need []change) waiting {
	t.Helper()
	if len(need) > 64 {
		t.Fatal("the gallery uses one word for at most 64 withdrawals")
	}
	return waiting{need: need, missing: ^(^uint64(0) << len(need))}
}

func (w waiting) Observe() bool { return w.missing == 0 }

func (w waiting) Step(e change) waiting {
	if i := slices.Index(w.need, e); i >= 0 {
		w.missing &^= 1 << i
	}
	return w
}

func TestWithdrawalNotices(t *testing.T) {
	if !newWaiting(t, nil).Observe() {
		t.Fatal("an empty plan must be ready")
	}
	need := make([]change, 64)
	for i := range need {
		need[i] = change{Op: "leave", ID: fmt.Sprintf("guest-%d", i), Generation: 2}
	}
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
}

// This gallery withdraws whole pairs. Try Cy first after every change.
// Start a round on each distinct roster the host actually installs.
func changeGallery(t *testing.T, d decision, clients []visitor, start func([]visitor)) {
	t.Helper()
	raw, err := os.ReadFile("batch.json")
	if err != nil {
		t.Fatal(err)
	}
	if fmt.Sprintf("%x", sha256.Sum256(raw)) != d.Digest {
		t.Fatal("different batch")
	}
	var batch struct{ Handoff []change }
	if err := json.Unmarshal(raw, &batch); err != nil {
		t.Fatal(err)
	}
	w := newWaiting(t, d.Handoff.WaitFor)
	held := d.Handoff.Hold
	if len(w.need) != 1 || len(held) != 1 || held[0].ID != "Cy" {
		t.Fatal("expected one wait for Cy")
	}
	stale := w.need[0]
	stale.Generation++
	if w.Step(stale).Observe() {
		t.Fatal("another generation released Cy")
	}
	// Record installations in visibility order. A notice alone does
	// not change the roster, and the proposal need not be in this order.
	applied := struct {
		Format string   `json:"format"`
		Plan   string   `json:"plan_sha256"`
		Events []change `json:"events"`
	}{Format: "koto/applied/1", Plan: d.Proof.Certificate}
	pending := batch.Handoff
	for len(pending) > 0 {
		i := slices.IndexFunc(pending, func(e change) bool { return !slices.Contains(held, e) || w.Observe() })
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
			clients = append(clients, v)
		default:
			t.Fatal("unexpected gallery change", e)
		}
		applied.Events = append(applied.Events, e)
		w = w.Step(e)
		pending = slices.Delete(pending, i, i+1)
		t.Logf("%s %s at generation %d, now %v", e.Op, e.ID, e.Generation, clients)
		start(clients)
	}
	raw, err = json.Marshal(applied)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile("applied.json", raw, 0600); err != nil {
		t.Fatal(err)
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
	for _, phase := range []string{"preview", "withdraw", "open", "handoff"} {
		raw, err := os.ReadFile(phase + ".json")
		if err != nil {
			t.Fatal(err)
		}
		var d decision
		if err := json.Unmarshal(raw, &d); err != nil {
			t.Fatal(err)
		}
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
			var receipt struct {
				Source string `json:"source_sha256"`
			}
			path := []string{"ready/visitor.go.json", "ready/guide.go.json"}[i]
			raw, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if err := json.Unmarshal(raw, &receipt); err != nil {
				t.Fatal(err)
			}
			if d.Participants[i].Name != role || d.Participants[i].Source != receipt.Source {
				t.Fatalf("%s: wrong source for %s", phase, role)
			}
			pair[i] = record{Role: role, Source: receipt.Source}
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
		if phase == "handoff" {
			changeGallery(t, d, clients, start)
		} else {
			start(clients)
		}
	}
	raw, err := json.Marshal(history)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile("calls.json", raw, 0600); err != nil {
		t.Fatal(err)
	}
}
