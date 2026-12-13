// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"crypto/sha256"
	"fmt"
	"io"
	"os"
	"slices"
	"sync"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/lobby/ready"
	"code.hybscloud.com/koto/examples/lobby/referee"
	"code.hybscloud.com/koto/examples/lobby/referee/postpone"
	"code.hybscloud.com/koto/examples/lobby/referee/revised"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
)

type queuedVote struct {
	Peer int  `json:"peer"`
	Vote bool `json:"vote"`
}

type queueReport struct {
	Left, Right *bool
	Witness     []queuedVote
	Disclosures []struct{ Peer, Entries int }
}

// A successful installation hears from just the table selected by Lean.
// For a refusal, replay the counterexample with all available ballots.
func (r queueReport) published(t *testing.T) [2]*bool {
	t.Helper()
	available := [2]*bool{r.Left, r.Right}
	if r.Witness != nil {
		if len(r.Disclosures) != 0 {
			t.Fatalf("split-vote witness accompanied by unexpected disclosures %v", r.Disclosures)
		}
		return available
	}
	if len(r.Disclosures) != 1 {
		t.Fatalf("expected one sufficient table report, got %v", r.Disclosures)
	}
	answer := r.Disclosures[0]
	if answer.Peer < 1 || answer.Peer > 2 || answer.Entries != 1 || available[answer.Peer-1] == nil {
		t.Fatalf("invalid table report %v for the published votes", answer)
	}
	var known [2]*bool
	known[answer.Peer-1] = available[answer.Peer-1]
	return known
}

// Each read makes one nonblocking attempt. The same host owns the
// suspended first receive before and after installing the revised role.
type pollBallot struct {
	*sessionStream
	pending *kont.Suspension[byte]
}

func (p *pollBallot) Read(buf []byte) (int, error) {
	if len(buf) == 0 {
		return 0, nil
	}
	if p.pending == nil {
		_, p.pending = takt.Step(kont.ExprPerform(sess.Recv[byte]{}))
	}
	var err error
	buf[0], p.pending, err = sess.Advance(p.endpoint, p.pending)
	if err != nil {
		return 0, err
	}
	return 1, nil
}

// Publish the known votes after the original referee suspends. A table
// with an unknown vote writes just before the corresponding receive.
func runQueuedReferee(t *testing.T, known [2]*bool, votes [2]bool, resume *uint32) bool {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	var table [2]io.ReadWriteCloser
	var route []wire.StreamPeer
	var first *pollBallot
	send := func(i int) {
		t.Helper()
		var b byte
		if votes[i] {
			b = 1
		}
		if n, err := table[i].Write([]byte{b}); n != 1 || err != nil {
			t.Fatalf("table %d sent %d ballot bytes: %v", i+1, n, err)
		}
	}
	for i, name := range []string{"left", "right"} {
		local, peer, err := sessionPair(ctx)
		if err != nil {
			t.Fatal(err)
		}
		defer local.Close()
		defer peer.Close()
		table[i] = peer
		var stream io.ReadWriter = local
		if i == 0 {
			first = &pollBallot{sessionStream: local.(*sessionStream)}
			stream = first
		}
		route = append(route, wire.StreamPeer{Name: name, Conn: stream})
	}
	host := wire.NewStreams(append(route, route...))
	step := new(referee.Original).Step
	if n, _, done, err := step(host); n != 0 || done || !iox.IsWouldBlock(err) || first.pending == nil || host.Committed() != 0 {
		t.Fatalf("first receive moved %d bytes, done=%t, err=%v", n, done, err)
	}
	for i, vote := range known {
		if vote != nil {
			send(i)
		}
	}
	if resume != nil {
		pc := *resume
		step = func(h *referee.Host) (uint64, bool, bool, error) { return revised.StepAt(&pc, h) }
	}
	// The release poll also returns the verdict.
	for i := range 5 {
		if i < 2 && known[i] == nil {
			send(i)
		}
		if _, _, done, err := step(host); err != nil || done {
			t.Fatalf("poll %d returned done=%t, err=%v", i, done, err)
		}
	}
	_, verdict, done, err := step(host)
	if err != nil || !done || first.pending != nil || !host.Finished() || host.Committed() != 6 {
		t.Fatalf("referee returned done=%t, err=%v with %d commitments", done, err, host.Committed())
	}
	want := []wire.Frame{{Peer: "left", Value: votes[0]}, {Peer: "right", Value: votes[1]},
		{Peer: "left", Sent: true, Value: verdict}, {Peer: "right", Sent: true, Value: verdict}}
	if !slices.Equal(host.Frames, want) {
		t.Fatalf("expected %v, got %v", want, host.Frames)
	}
	for i, peer := range table {
		var buf [1]byte
		if _, err := io.ReadFull(peer, buf[:]); err != nil || buf[0] > 1 || (buf[0] == 1) != verdict {
			t.Fatalf("table %d read %v for verdict %t: %v", i+1, buf, verdict, err)
		}
	}
	return verdict
}

func TestQueuedReplacement(t *testing.T) {
	var reports []queueReport
	if err := readJSON("queued.json", &reports); err != nil {
		t.Fatal(err)
	}
	// Each table can report no value yet, false, or true.
	option := func(b *bool) int {
		if b == nil {
			return 0
		}
		if *b {
			return 2
		}
		return 1
	}
	seen := make(map[[2]int]bool)
	var pairs, accepted int
	for _, report := range reports {
		key := [2]int{option(report.Left), option(report.Right)}
		if seen[key] {
			t.Fatalf("duplicate report %v", key)
		}
		seen[key] = true
		known := report.published(t)
		different := false
		for _, left := range []bool{false, true} {
			for _, right := range []bool{false, true} {
				if known[0] != nil && *known[0] != left || known[1] != nil && *known[1] != right {
					continue
				}
				votes := [2]bool{left, right}
				pairs++
				old := runQueuedReferee(t, known, votes, nil)
				newVerdict := runQueuedReferee(t, known, votes, new(uint32))
				if old != (left && right) || newVerdict != left {
					t.Fatalf("votes %v returned %t and %t", votes, old, newVerdict)
				}
				if old != newVerdict {
					different = true
					if !slices.Equal(report.Witness, []queuedVote{{1, left}, {2, right}}) {
						t.Fatalf("report %v separates on %v, Lean returned %v", key, votes, report.Witness)
					}
				}
			}
		}
		if different != (report.Witness != nil) {
			t.Fatalf("report %v has separating execution %t and witness %v", key, different, report.Witness)
		}
		if !different {
			accepted++
		}
	}
	if len(seen) != 9 {
		t.Fatalf("checked %d of nine reports", len(seen))
	}
	t.Logf("%d reports, %d safe, %d compatible completions, %d machine runs", len(seen), accepted, pairs, 2*pairs)
}

type progressReport struct {
	Role     string
	Position int
}

type roleDecision struct {
	Format            string
	Role              string
	Accepted          bool
	OldPC             uint32   `json:"old_pc"`
	ResumePC          *uint32  `json:"resume_pc"`
	OnPassPC          *uint32  `json:"on_pass_pc"`
	CandidateHash     string   `json:"candidate_sha256"`
	CurrentPublishers []string `json:"current_publishers"`
	Participants      []struct {
		Name string
		Hash string `json:"source_sha256"`
	}
	Reports []struct {
		Sender           string
		RequiredPosition int `json:"required_position"`
		Values           []bool
	}
	Requirements   [][]progressReport
	Counterexample []struct {
		Operation, Peer string
		Value           bool
	}
}

// The installer checks each clause using only the observed participant.
func (d roleDecision) confirmedBy(report progressReport) bool {
	for _, clause := range d.Requirements {
		if !slices.ContainsFunc(clause, func(choice progressReport) bool {
			return choice.Role == report.Role && choice.Position <= report.Position
		}) {
			return false
		}
	}
	return true
}

func readChange(t *testing.T, room, report, candidate string) (roleDecision, map[string]expected) {
	t.Helper()
	var record struct{ Decision roleDecision }
	if err := readJSON(report, &record); err != nil {
		t.Fatal(err)
	}
	d := record.Decision
	data, err := os.ReadFile(candidate)
	if err != nil {
		t.Fatal(err)
	}
	if d.CandidateHash != fmt.Sprintf("%x", sha256.Sum256(data)) {
		t.Fatalf("%s: decision identifies another candidate", report)
	}
	var original prediction
	if err := readJSON(room+"-link.json", &original); err != nil {
		t.Fatal(err)
	}
	expected, err := original.endpoints()
	if err != nil {
		t.Fatal(err)
	}
	if len(d.Participants) != 15 || len(d.Participants) != len(expected) {
		t.Fatalf("%s: incomplete installation", report)
	}
	for _, role := range d.Participants {
		if expected[role.Name].sourceSHA256 != role.Hash {
			t.Fatalf("%s: input differs for %s", report, role.Name)
		}
	}
	return d, expected
}

func TestLinkedRoleChange(t *testing.T) {
	for _, room := range []string{"left-away", "right-away"} {
		d, expected := readChange(t, room, room+"-change.json", "referee/revised.kir")
		left := room == "right-away"
		sender := progressReport{"table1", 3}
		if d.Role != "referee" || d.OldPC != 0 || d.Accepted != !left || (d.ResumePC != nil) != d.Accepted ||
			len(d.Reports) != 1 || d.Reports[0].Sender != sender.Role || d.Reports[0].RequiredPosition != sender.Position ||
			!slices.Equal(d.Reports[0].Values, []bool{left}) || len(d.Requirements) != 1 ||
			!slices.Equal(d.Requirements[0], []progressReport{sender}) {
			t.Fatalf("%s: unexpected decision %+v", room, d)
		}
		if d.Accepted && d.Counterexample != nil {
			t.Fatalf("%s: accepted with a counterexample", room)
		}
		if !d.Accepted {
			w := d.Counterexample
			if len(w) != 2 || w[0].Peer != "table1" || w[1].Peer != "table2" ||
				w[0].Operation != "receive" || w[1].Operation != "receive" || !w[0].Value || w[1].Value {
				t.Fatalf("%s: unexpected separating ports %v", room, w)
			}
		}
		for _, right := range []bool{false, true} {
			if got := runQueuedReferee(t, [2]*bool{&left, nil}, [2]bool{left, right}, d.ResumePC); got != (left && right) {
				t.Fatalf("%s: installed referee returned %t for votes %t, %t", room, got, left, right)
			}
		}
		runAfterReport(t, room, expected, d, 0, "table2", sender, revised.StepAt)
	}
}

// Either negative vote fixes the outcome. Hold the other table at entry
// until after installation, then check every participant's complete trace.
func TestAlternativeReports(t *testing.T) {
	const room = "both-away"
	d, expected := readChange(t, room, "either-table.json", "testdata/revision/postpone.koto")
	either := []progressReport{{"table1", 3}, {"table2", 3}}
	if d.Format != "koto/role-guard/1" || d.Role != "referee" || d.Accepted ||
		d.OldPC != 0 || d.ResumePC != nil || d.OnPassPC == nil || *d.OnPassPC != 0 ||
		len(d.Counterexample) != 2 || !d.Counterexample[0].Value || !d.Counterexample[1].Value ||
		len(d.Reports) != 0 || len(d.Requirements) != 1 || !slices.Equal(d.Requirements[0], either) ||
		!slices.Equal(d.CurrentPublishers, []string{"table1", "table2"}) {
		t.Fatalf("unexpected derived guard %+v", d)
	}
	var compiled struct {
		Source string `json:"source_sha256"`
	}
	if err := readJSON("referee/postpone/machine.go.json", &compiled); err != nil || compiled.Source != d.CandidateHash {
		t.Fatalf("compiled referee and installation differ: %s, %v", compiled.Source, err)
	}
	for i, sender := range either {
		if d.confirmedBy(progressReport{sender.Role, sender.Position - 1}) {
			t.Fatal("a table reported before sending its vote")
		}
		runAfterReport(t, room, expected, d, 0, either[1-i].Role, sender, postpone.StepAt)
	}
}

func TestSiblingReport(t *testing.T) {
	const room = "right-away"
	d, expected := readChange(t, room, "player-change.json", "testdata/revision/declined.koto")
	sibling := progressReport{"player2", 2}
	if d.Format != "koto/role-guard/1" || d.Role != "player1" || !d.Accepted || d.OldPC != 1 ||
		d.ResumePC == nil || *d.ResumePC != 1 || d.OnPassPC == nil || *d.OnPassPC != 1 ||
		!slices.Equal(d.CurrentPublishers, []string{"table3"}) ||
		len(d.Reports) != 0 || len(d.Requirements) != 1 ||
		!slices.Equal(d.Requirements[0], []progressReport{{"table3", 5}, sibling}) {
		t.Fatalf("unexpected player change %+v", d)
	}
	var compiled struct {
		Source string `json:"source_sha256"`
	}
	if err := readJSON("ready/declined.go.json", &compiled); err != nil || compiled.Source != d.CandidateHash {
		t.Fatalf("compiled player and installation differ: %s, %v", compiled.Source, err)
	}
	runAfterReport(t, room, expected, d, 1, "", sibling, ready.DeclinedAt)
}

type poll func(*wire.Port) (uint64, bool, bool, error)

func (p poll) Step(h *wire.Port) (uint64, bool, bool, error) { return p(h) }

// Holds the focus at a call boundary. Other players can advance while the
// installer waits for one monotone report on four-slot session data queues.
func runAfterReport(t *testing.T, room string, expected map[string]expected, d roleDecision,
	held int, parked string, report progressReport, stepAt func(*uint32, *wire.Port) (uint64, bool, bool, error)) {
	t.Helper()
	n, err := readNetwork(room+".json", expected)
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	pipes := make(roomStreams)
	var owners sync.WaitGroup
	defer func() { cancel(); pipes.close(); owners.Wait() }()
	players := make(map[string]participant, len(n.Roles))
	published := make(chan progressReport, 1)
	for _, r := range n.Roles {
		route, err := pipes.route(ctx, r, "sess", false)
		if err != nil {
			t.Fatal(err)
		}
		m, err := machine(r.Source)
		if err != nil {
			t.Fatal(err)
		}
		if r.Name == "referee" {
			m = new(referee.Original)
		}
		if r.Name == report.Role {
			step := m.Step
			m = poll(func(h *wire.Port) (uint64, bool, bool, error) {
				before := h.Committed()
				n, v, done, err := step(h)
				if err == nil && before < report.Position && h.Committed() >= report.Position {
					published <- progressReport{r.Name, h.Committed()}
				}
				return n, v, done, err
			})
		}
		players[r.Name] = participant{r.Name, m, wire.NewStreams(route)}
	}
	focus := players[d.Role]
	for focus.port.Committed() < held {
		if _, _, done, err := focus.machine.Step(focus.port); err != nil || done {
			t.Fatalf("%s: could not reach focus position %d: %v", room, held, err)
		}
	}
	if old, ok := focus.machine.(*ready.Role); ok && old.Address() != d.OldPC {
		t.Fatalf("compiled player is at %d, certificate expects %d", old.Address(), d.OldPC)
	}
	done := make(chan result, len(players))
	start := func(p participant) { owners.Go(func() { play(p, false, false, done) }) }
	for id, p := range players {
		if id != d.Role && id != parked {
			start(p)
		}
	}
	select {
	case actual := <-published:
		if !d.confirmedBy(actual) {
			t.Fatalf("%s: report %+v fails the certified requirements", room, actual)
		}
	case <-ctx.Done():
		t.Fatalf("%s: did not receive %+v", room, report)
	}
	if focus.port.Committed() != held || parked != "" && players[parked].port.Committed() != 0 {
		t.Fatalf("%s: parked participant advanced", room)
	}
	// A guard prepared before the first vote can become true while we
	// wait. Only the live report above authorizes its conditional address.
	resume := d.ResumePC
	if d.Format == "koto/role-guard/1" {
		resume = d.OnPassPC
	}
	if resume != nil {
		pc := *resume
		focus.machine = poll(func(h *wire.Port) (uint64, bool, bool, error) { return stepAt(&pc, h) })
	}
	start(focus)
	if parked != "" {
		start(players[parked])
	}
	frames := 0
	for range players {
		r := <-done
		want := expected[r.name]
		if r.err != nil || r.value != want.value || !slices.Equal(r.frames, want.frames) {
			t.Fatalf("%s: %s returned %t, frames %v, error %v", room, r.name, r.value, r.frames, r.err)
		}
		frames += len(r.frames)
	}
	t.Logf("%s: checked %d roles and %d messages with %s held at %d and %s reporting %d",
		room, len(players), frames/2, d.Role, held, report.Role, report.Position)
}
