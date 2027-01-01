// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/lobby/table"
	"code.hybscloud.com/koto/examples/lobby/wire"
)

func lobbyRoutes(t *testing.T) (network, map[string]expected) {
	t.Helper()
	wired, err := readNetwork("split.json", nil)
	if err != nil {
		t.Fatal(err)
	}
	projection := make(map[string]expected)
	for _, role := range wired.Roles {
		data, err := os.ReadFile(role.Source)
		if err != nil {
			t.Fatal(err)
		}
		e := expected{source: role.Source, sourceSHA256: fmt.Sprintf("%x", sha256.Sum256(data))}
		switch role.Source {
		case "ready/role.koto", "away/role.koto":
			e.inferredActions = []int{1, 2}
		case "table/role.koto":
			e.inferredActions = []int{3, 4}
		}
		for _, peer := range role.Peers {
			e.frames = append(e.frames, wire.Frame{Peer: peer})
		}
		projection[role.Name] = e
	}
	return wired, projection
}

func writeNetwork(t *testing.T, n network) string {
	t.Helper()
	data, err := json.Marshal(n)
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(t.TempDir(), "network.json")
	if err := os.WriteFile(path, data, 0600); err != nil {
		t.Fatal(err)
	}
	return path
}

func TestAmbiguousSource(t *testing.T) {
	path := filepath.Join(t.TempDir(), "room.json")
	const room = `{"format":"koto/link/1","roles":[{"name":"player7","source":"ready/role.koto","Source":"away/role.koto","peers":["table6","table6"]}]}`
	if err := os.WriteFile(path, []byte(room), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := readNetwork(path, nil); err == nil || !strings.Contains(err.Error(), "duplicate") {
		t.Fatalf("expected an ambiguous source, got %v", err)
	}
}

func TestPredictedVotes(t *testing.T) {
	const negative = `{"Type":"Bool","Bool":false}`
	const missing = `{"Type":"Bool"}`
	const empty = `{"Type":"Bool","Bool":null}`
	const repeated = `{"Type":"Bool","Bool":true,"Bool":false}`
	const report = `{"format":"koto/link-result/1","participants":[
		{"name":"player7","value":%s},
		{"name":"table6","value":{"Type":"Bool","Bool":false}}
	],"messages":[{"sender":"player7","recipient":"table6","value":%s}]}`
	path := filepath.Join(t.TempDir(), "report.json")
	read := func(result, ballot string) (map[string]expected, error) {
		t.Helper()
		data := fmt.Sprintf(report, result, ballot)
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		var p prediction
		if err := readJSON(path, &p); err != nil {
			return nil, err
		}
		return p.endpoints()
	}
	plan, err := read(negative, negative)
	if err != nil || plan["player7"].value || len(plan["table6"].frames) != 1 || plan["table6"].frames[0].Value {
		t.Fatalf("explicit false: %+v, %v", plan, err)
	}
	for _, tc := range []struct{ result, ballot, want string }{
		{missing, negative, "player7"},
		{empty, negative, "player7"},
		{repeated, negative, "duplicate"},
		{negative, missing, "ballot"},
		{negative, empty, "ballot"},
		{negative, repeated, "duplicate"},
	} {
		if _, err := read(tc.result, tc.ballot); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("result %s, ballot %s: want %q, got %v", tc.result, tc.ballot, tc.want, err)
		}
	}
}

func TestInferredRoutes(t *testing.T) {
	wired, projection := lobbyRoutes(t)
	inferred, err := readNetwork("inferred.json", projection)
	if err != nil || !reflect.DeepEqual(inferred, wired) {
		t.Fatalf("resolved routes differ from explicit routes: %v", err)
	}
	if _, err := readNetwork("inferred.json", nil); err == nil {
		t.Fatal("ran a partial network without a checked projection")
	}
	if _, err := readNetwork("split.json", projection); err != nil {
		t.Fatalf("could not add pins agreeing with the checked routes: %v", err)
	}
	// Dropping the referee's original pins loses proof premises.
	wired.Roles[0].Peers = nil
	if _, err := readNetwork(writeNetwork(t, wired), projection); err == nil || !strings.Contains(err.Error(), "did not infer") {
		t.Fatalf("reused a result for weaker declarations: %v", err)
	}
	projection["table1"].frames[0].Peer = "player1"
	if _, err := readNetwork("inferred.json", projection); err == nil {
		t.Fatal("accepted projection contradicting an explicit peer hint")
	}
}

func TestCheckedMachineSelection(t *testing.T) {
	wired, projection := lobbyRoutes(t)
	// An installation can name an existing compiled source at another path.
	checked := projection["referee"]
	alias := checked
	alias.source = "officials/judge.koto"
	wired.Roles[0].Source = alias.source
	path := writeNetwork(t, wired)
	wired.Roles[0].Source = checked.source
	if _, err := readNetwork(path, projection); err == nil || !strings.Contains(err.Error(), "manifest selects") {
		t.Fatalf("reused a report with a different source selector: %v", err)
	}
	projection["referee"] = alias
	got, err := readNetwork(path, projection)
	if err != nil || !reflect.DeepEqual(wired, got) {
		t.Fatalf("could not bind checked source alias to compiled machine: %v", err)
	}
	alias.sourceSHA256 = strings.Repeat("0", 64)
	projection["referee"] = alias
	if _, err := readNetwork(path, projection); err == nil || !strings.Contains(err.Error(), "no installed machine") {
		t.Fatalf("accepted an uncompiled checked source: %v", err)
	}
}

func TestLinkReportRequiresSource(t *testing.T) {
	_, projection := lobbyRoutes(t)
	e := projection["referee"]
	e.source = ""
	projection["referee"] = e
	for _, manifest := range []string{"split.json", "inferred.json"} {
		if _, err := readNetwork(manifest, projection); err == nil || !strings.Contains(err.Error(), "missing source") {
			t.Errorf("%s: expected missing source error, got %v", manifest, err)
		}
	}
}

func TestLinkReportRequiresInferenceEvidence(t *testing.T) {
	_, projection := lobbyRoutes(t)
	for name, e := range projection {
		e.inferredActions = nil
		projection[name] = e
	}
	if _, err := readNetwork("inferred.json", projection); err == nil || !strings.Contains(err.Error(), "rerun koto link") {
		t.Fatalf("accepted omitted peers without inference evidence: %v", err)
	}
}

func TestLiveTables(t *testing.T) {
	testLiveTables(t, "pipe")
}

func TestTableHandoffBeforeReceipt(t *testing.T) {
	left, right := net.Pipe()
	defer left.Close()
	defer right.Close()
	if err := right.SetDeadline(time.Now().Add(5 * time.Second)); err != nil {
		t.Fatal(err)
	}
	peer := make(chan error, 1)
	go func() {
		if _, err := right.Write([]byte{1}); err != nil {
			peer <- err
			return
		}
		var ack [1]byte
		_, err := io.ReadFull(right, ack[:])
		if err == nil && ack[0] != 0xa5 {
			err = fmt.Errorf("wrong receipt %x", ack[0])
		}
		peer <- err
	}()
	s := &receiptCuts{ReadWriteCloser: left}
	p := wire.NewStreams([]wire.StreamPeer{{Name: "player", Conn: s, Receipt: true}})
	var calls wire.CallLog
	var marks atomic.Uint64
	p.RecordCalls(&calls, &marks)
	role := new(table.Role)
	if n, _, done, err := role.Step(p); n != 1 || done || err != iox.ErrWouldBlock || p.Committed() != 0 {
		t.Fatalf("first worker: progress=%d done=%t err=%v frames=%v", n, done, err, p.Frames)
	}
	result := make(chan error, 1)
	go func() {
		if n, _, done, err := role.Step(p); n != 0 || done || err != iox.ErrMore || p.Committed() != 0 {
			result <- fmt.Errorf("receipt write: progress=%d done=%t err=%v frames=%v", n, done, err, p.Frames)
			return
		}
		if n, _, done, err := role.Step(p); n != 0 || done || err != nil || p.Committed() != 1 {
			result <- fmt.Errorf("commit: progress=%d done=%t err=%v frames=%v", n, done, err, p.Frames)
			return
		}
		result <- nil
	}()
	if err := <-result; err != nil {
		t.Fatal(err)
	}
	if err := <-peer; err != nil {
		t.Fatal(err)
	}
	if s.ballots != 0 || s.receipts != 1 || len(p.Frames) != 1 || p.Frames[0] != (wire.Frame{Peer: "player", Value: true}) {
		t.Fatalf("successor wrote %d ballots, %d receipts, observed %v", s.ballots, s.receipts, p.Frames)
	}
	want := []wire.Poll{
		{Enter: 1, Leave: 2, Request: []any{"recv", "player", "Bool"}, Reply: []any{"wouldBlock"}},
		{Enter: 3, Leave: 4, Request: []any{"recv", "player", "Bool"}, Reply: []any{"errMore"}},
		{Enter: 5, Leave: 6, Request: []any{"recv", "player", "Bool"}, Reply: []any{"ok", true}},
	}
	if !reflect.DeepEqual(calls.Polls, want) {
		t.Fatalf("recorded host polls across handoff: got %v, want %v", calls.Polls, want)
	}
}

func testLiveTables(t *testing.T, transport string) {
	t.Helper()
	for _, tc := range []struct {
		network string
		ready   bool
	}{{"split.json", false}, {"unanimous.json", true}} {
		var n network
		if err := readJSON(tc.network, &n); err != nil {
			t.Fatal(err)
		}
		for _, mode := range []struct{ handoff, lose bool }{{}, {true, false}, {true, true}} {
			ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
			res, err := run(ctx, n, 8, transport, mode.handoff, mode.lose, nil, nil)
			cancel()
			want := 0
			if mode.handoff {
				want = 48
			}
			if err != nil || res != (stats{120, 224, want, tc.ready}) {
				t.Fatalf("%s / %+v: %+v, %v", tc.network, mode, res, err)
			}
		}
	}
}

func TestRejectChangedPrediction(t *testing.T) {
	var n network
	if err := readJSON("unanimous.json", &n); err != nil {
		t.Fatal(err)
	}
	bad := map[string]expected{}
	for _, r := range n.Roles {
		bad[r.Name] = expected{value: true, frames: make([]wire.Frame, len(r.Peers))}
	}
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	if _, err := room(ctx, n, "pipe", true, false, bad, nil, machine); err == nil {
		t.Fatal("accepted the wrong wire payloads")
	}
}

func TestIdenticalVotesKeepPeerAndDirection(t *testing.T) {
	var n network
	if err := readJSON("unanimous.json", &n); err != nil {
		t.Fatal(err)
	}
	expectedRoles := map[string]expected{}
	for _, r := range n.Roles {
		directions := map[string]string{"ready/role.koto": "sr", "table/role.koto": "rrsrss", "referee/role.koto": "rrss"}[r.Source]
		e := expected{value: true}
		for i, peer := range r.Peers {
			e.frames = append(e.frames, wire.Frame{Peer: peer, Sent: directions[i] == 's', Value: true})
		}
		expectedRoles[r.Name] = e
	}
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	if _, err := room(ctx, n, "pipe", true, false, expectedRoles, nil, machine); err != nil {
		t.Fatal(err)
	}
	frame := &expectedRoles["player1"].frames[0]
	peer := frame.Peer
	frame.Peer = "table4"
	if _, err := room(ctx, n, "pipe", true, false, expectedRoles, nil, machine); err == nil {
		t.Fatal("accepted identical vote sent to wrong table")
	}
	frame.Peer, frame.Sent = peer, false
	if _, err := room(ctx, n, "pipe", true, false, expectedRoles, nil, machine); err == nil {
		t.Fatal("accepted receive in place of send")
	}
}
