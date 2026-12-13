// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"fmt"
	"slices"
	"sync"
	"testing"
	"time"

	"code.hybscloud.com/koto/examples/lobby/referee"
	"code.hybscloud.com/koto/examples/lobby/wire"
)

type pairDecision struct {
	Format, Role string
	Accepted     bool
	Candidate    string `json:"candidate_sha256"`
	OnPass       *int   `json:"on_pass_pc"`
	Participants []struct {
		Name   string
		Digest string `json:"source_sha256"`
	}
	Entry int
	Rows  []struct {
		Role              string
		Position, Yes, No int
	}
}

func TestPairDecisions(t *testing.T) {
	var pred prediction
	var record struct{ Decision pairDecision }
	var installed struct {
		Digest string `json:"source_sha256"`
	}
	for file, out := range map[string]any{
		"pairs-link.json": &pred, "branches.json": &record, "referee/approved.go.json": &installed,
	} {
		if err := readJSON(file, out); err != nil {
			t.Fatal(err)
		}
	}
	decision := record.Decision
	want, err := pred.endpoints()
	if err != nil {
		t.Fatal(err)
	}
	n, err := readNetwork("pairs.json", want)
	if err != nil {
		t.Fatal(err)
	}
	if len(n.Roles) != 19 || len(pred.Messages) != 36 || len(want) != len(n.Roles) {
		t.Fatal("expected twelve players, six tables and a referee")
	}
	if decision.Format != "koto/role-branches/1" || decision.Role != "referee" || decision.Accepted ||
		decision.OnPass == nil || *decision.OnPass != 0 || len(decision.Rows) != 6 ||
		installed.Digest == "" || installed.Digest != decision.Candidate || len(decision.Participants) != len(n.Roles) {
		t.Fatalf("unexpected referee decision: %+v", decision)
	}
	inferred := 0
	for _, p := range pred.Participants {
		inferred += len(p.InferredActions)
	}
	if inferred != len(pred.Messages) {
		t.Fatalf("inferred %d reciprocal peers, want %d", inferred, len(pred.Messages))
	}
	for i, p := range decision.Participants {
		if n.Roles[i].Name != p.Name || want[p.Name].sourceSHA256 != p.Digest {
			t.Fatalf("participant %d differs from the linked room", i)
		}
	}
	// Each table is waiting, has sent privately, or has sent and reported.
	// Enumerate every subset of reports for every set of completed sends.
	rooms, changes := 0, 0
	for sent := range 64 {
		for reports := sent; ; reports = (reports - 1) & sent {
			rooms++
			if runPairRoom(t, n, want, decision, sent, reports) {
				changes++
			}
			if reports == 0 {
				break
			}
		}
	}
	// Of nine states for a pair, eight lack two confirmations.
	if rooms != 729 || rooms-changes != 8*8*8 {
		t.Fatalf("changed referee in %d of %d rooms, want 217 of 729", changes, rooms)
	}
	t.Logf("%d rooms, %d replacements, %d original referees, %d messages, %d returns",
		rooms, changes, rooms-changes, rooms*len(pred.Messages), rooms*len(want))
}

// Each player has cast a ballot. Only the selected tables have computed
// and queued their replies. The referee still owns the same six streams.
func runPairRoom(t *testing.T, n network, want map[string]expected, d pairDecision, sent, reports int) bool {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	pipes := make(roomStreams)
	var owners sync.WaitGroup
	defer func() { cancel(); pipes.close(); owners.Wait() }()
	room := make(map[string]participant)
	for _, r := range n.Roles {
		m, err := machine(r.Source)
		if err != nil {
			t.Fatal(err)
		}
		peers, err := pipes.route(ctx, r, "sess", false)
		if err != nil {
			t.Fatal(err)
		}
		room[r.Name] = participant{r.Name, m, wire.NewStreams(peers)}
	}
	advance := func(p participant, count int) {
		for range count {
			if _, done, err := settledStep(p); err != nil || done {
				t.Fatalf("%06b: %s finished early: %v", sent, p.name, err)
			}
		}
		if p.port.Committed() != count {
			t.Fatalf("%s committed %d, want %d", p.name, p.port.Committed(), count)
		}
	}
	for _, r := range n.Roles {
		if r.Source == "ready/role.koto" {
			advance(room[r.Name], 1)
		}
	}
	available := make(map[string]bool)
	for i := range 6 {
		name := fmt.Sprintf("table%d", i+1)
		if sent&(1<<i) != 0 {
			advance(room[name], 3)
		}
		available[name] = reports&(1<<i) != 0
	}

	// Read only the reports visited by the emitted program. Independently
	// compute the direct left-to-right trace, including skipped partners.
	var observed, direct []string
	pc := d.Entry
	for pc >= 2 {
		row := d.Rows[pc-2]
		observed = append(observed, row.Role)
		next := row.No
		if row.Position != 3 {
			t.Fatalf("expected a table vote, got %+v", row)
		}
		if available[row.Role] && room[row.Role].port.Committed() >= row.Position {
			next = row.Yes
		}
		if next < 0 || next >= pc {
			t.Fatalf("invalid jump %d -> %d", pc, next)
		}
		pc = next
	}
	win := false
	for left := 0; left < 6 && !win; left += 2 {
		direct = append(direct, fmt.Sprintf("table%d", left+1))
		if reports&(1<<left) != 0 {
			direct = append(direct, fmt.Sprintf("table%d", left+2))
			win = reports&(2<<left) != 0
		}
	}
	if (pc == 1) != win || !slices.Equal(observed, direct) {
		t.Fatalf("sent %06b reports %06b: pc %d after %v, want %t after %v", sent, reports, pc, observed, win, direct)
	}
	if pc == 1 {
		p := room[d.Role]
		p.machine = new(referee.Approved)
		room[d.Role] = p
	}

	done := make(chan result, len(room))
	for _, p := range room {
		owners.Go(func() { play(p, false, false, done) })
	}
	for range room {
		r := <-done
		e := want[r.name]
		if r.err != nil || r.value != e.value || !slices.Equal(r.frames, e.frames) {
			t.Fatalf("sent %06b reports %06b: %s got %t %v (%v), want %t %v", sent, reports, r.name, r.value, r.frames, r.err, e.value, e.frames)
		}
	}
	return pc == 1
}
