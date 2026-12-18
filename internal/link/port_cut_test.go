// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

const portPair = "../../examples/ports/pair.json"

// The observed turn only sees Scout. A local rule must also be right when
// the player chooses Red or Blue, including after a transfer of the worker.
func TestPortChoiceReplay(t *testing.T) {
	requireLinkLean(t)
	dir := t.TempDir()
	copyInput := func(name string) string {
		t.Helper()
		data, err := os.ReadFile(filepath.Join("../../examples/ports", name))
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	path := filepath.Join(dir, "pair.json")
	calls := filepath.Join(dir, "calls.json")
	writeLog(t, path, copyInput("pair.json"))
	player := copyInput("player.koto")
	court := copyInput("court.koto")
	// The player's choice compiles to a constant. The court observes the
	// payload of Play and uses both its tag and a nested decision.
	send := strings.Replace(player, "Turn(Scout, true)", "Turn(choose[(), (): Scout], true)", 1)
	view := "choose[turn.move, Red: Blue, Blue: Red, Scout: Red | Scout, Scout: Blue | Scout]"
	receive := strings.Replace(court, "turn.move", "choose["+view+", Red: Scout, Blue: Red, Scout: Scout]", 1)
	writeLog(t, filepath.Join(dir, "player.koto"), send)
	writeLog(t, filepath.Join(dir, "court.koto"), receive)
	log := strings.NewReplacer(
		verify.Digest([]byte(player)), verify.Digest([]byte(send)),
		verify.Digest([]byte(court)), verify.Digest([]byte(receive)),
		`"worker":1`, `"worker":2`,
		`{"kind":"move","worker":0,"owner":0}`, `{"kind":"move","worker":0,"owner":0},{"kind":"move","worker":1,"owner":0}`,
	).Replace(portLog(t))
	writeLog(t, calls, log)
	report, cert, err := link.PreparePortCut(path, calls, 2)
	if err != nil {
		t.Fatal(err)
	}
	if !report.Execution.Complete || report.Returns["court"] != 2 || report.Returns["player"] != 2 {
		t.Fatal(report)
	}
	if strings.Count(cert, "theorem projectedMeaning") != 2 {
		t.Fatal("expected the decision of each participant to be checked against the joint plan")
	}
	if _, err := verify.CheckPortLink(t.Context(), cert, path, calls); err != nil {
		t.Fatal(err)
	}
	// Requiring Blue instead of Red at the second tag does not change
	// the observed play. The certificate must still reject the old tree.
	changed := strings.Replace(cert, "rows1 : List Choice.Rows := [[[2]],[[0]],[[2]]]", "rows1 : List Choice.Rows := [[[2]],[[1]],[[2]]]", 1)
	if _, err := verify.CheckPortLink(t.Context(), changed, path, calls); err == nil || !strings.Contains(err.Error(), "Choice.checked") {
		t.Fatalf("expected rejection at the unobserved tag, got %v", err)
	}
}

func portLog(t *testing.T) string {
	t.Helper()
	data, err := os.ReadFile("../../examples/ports/calls.json")
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func writeLog(t *testing.T, path, data string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
}

func portPrefix(t *testing.T, player, court int) string {
	t.Helper()
	var log struct {
		Format   string `json:"format"`
		Manifest string `json:"manifest_sha256"`
		Roles    []struct {
			Name     string            `json:"name"`
			Source   string            `json:"source_sha256"`
			Requests json.RawMessage   `json:"requests,omitempty"`
			Events   []json.RawMessage `json:"events"`
		} `json:"roles"`
	}
	if err := json.Unmarshal([]byte(portLog(t)), &log); err != nil {
		t.Fatal(err)
	}
	log.Roles[0].Events = log.Roles[0].Events[:player]
	log.Roles[1].Events = log.Roles[1].Events[:court]
	data, err := json.Marshal(log)
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

// These indices are lengths of the actual logs, including retries, moves
// and physical completions. The oracle counts no schedule positions.
func TestPortCuts(t *testing.T) {
	path := filepath.Join(t.TempDir(), "calls.json")
	for p := 0; p <= 10; p++ {
		for q := 0; q <= 7; q++ {
			writeLog(t, path, portPrefix(t, p, q))
			report, _, err := link.PreparePortCut(portPair, path, 2)
			possible := (q < 1 || p >= 3) && (q < 3 || p >= 8) && (p < 9 || q >= 5)
			if !possible {
				if err == nil || !strings.Contains(err.Error(), "committed before") {
					t.Fatalf("accepted or misclassified impossible cut (%d,%d): %v", p, q, err)
				}
				continue
			}
			if err != nil {
				t.Fatalf("cut (%d,%d): %v", p, q, err)
			}
			c := report.Execution
			checkNext(t, c, p, q)
			checkRounds(t, c, p, q)
			if c.Complete != (p == 10 && q == 7) || c.Polls+int(c.Remaining) > 30 ||
				(len(c.Roles["player"].Live) == 1) != (p >= 2 && p < 7) {
				t.Fatalf("cut (%d,%d): %+v", p, q, c)
			}
			var ranks []uint32
			transit := 0
			for _, d := range c.InFlight {
				if d.Ticket == 1 && d.Rank == nil && d.From == "player" && d.To == "court" {
					transit++
				} else if d.Ticket == 0 && d.Rank != nil {
					ranks = append(ranks, *d.Rank)
				} else {
					t.Fatalf("unexpected delivery %+v", d)
				}
			}
			claims := 0
			if p >= 1 && q < 7 {
				claims = 1
			}
			if (transit == 1) != (p >= 8 && q < 3) ||
				len(ranks) != 0 && len(ranks) != 1 ||
				(len(ranks) == 1 && ranks[0] == 6) != (p >= 3 && q < 1) ||
				(len(ranks) == 1 && ranks[0] == 2) != (q >= 5 && p < 9) ||
				len(c.Held)+transit != claims {
				t.Fatalf("cut (%d,%d): held=%+v pending=%+v", p, q, c.Held, c.InFlight)
			}
			if len(c.Held) != 0 {
				want := link.Holding{Ticket: 1, Role: "player", Slot: "frame"}
				switch {
				case q >= 3:
					want.Role, want.Slot = "court", "packet"
					// Reply, close, release. Moving after acceptance costs no round.
					want.RelinquishRound = min(3, 7-q)
				case p == 1:
					want.RelinquishRound = 2 // send, delegate
				case p == 7:
					want.RelinquishRound = 1 // the old worker's loan just settled
				}
				if c.Held[0] != want {
					t.Fatalf("cut (%d,%d): %+v", p, q, c.Held)
				}
			}
		}
	}
}

// Derive the expectations from the two event streams, including the gap
// between a last retry and the final completion on the old I/O owner.
func checkNext(t *testing.T, c *link.PortCut, p, q int) {
	t.Helper()
	var want []string
	if p < 10 {
		want = append(want, "player")
	}
	if q < 7 {
		want = append(want, "court")
	}
	if c.Next == nil || len(c.Next) != len(want) {
		t.Fatalf("cut (%d,%d): next=%+v", p, q, c.Next)
	}
	for i, a := range c.Next {
		var waiting []link.Occurrence
		var loans []trace.Key
		retries := uint32(2)
		if want[i] == "player" {
			if p >= 3 && p < 7 {
				loans = []trace.Key{{Token: 7, Generation: 1}}
			}
			if p == 8 && q < 5 {
				waiting = []link.Occurrence{{Role: "court", Position: 2}}
			}
			switch p {
			case 4, 5:
				retries = 1
			case 6, 7:
				retries = 0
			}
		} else {
			if q == 0 && p < 3 {
				waiting = []link.Occurrence{{Role: "player", Position: 1}}
			} else if (q == 1 || q == 2) && p < 8 {
				waiting = []link.Occurrence{{Role: "player", Position: 2}}
			}
			if q == 2 {
				retries = 1
			}
		}
		if a.Role != want[i] || a.RetriesLeft != retries || !slices.Equal(a.WaitingFor, waiting) ||
			!slices.Equal(a.BlockedBy, loans) || a.CanCommit != (waiting == nil && loans == nil) {
			t.Fatalf("cut (%d,%d): got %+v, want %s retries=%d waiting=%v loans=%v", p, q, a, want[i], retries, waiting, loans)
		}
	}
}

func TestPortCutBorrowers(t *testing.T) {
	dir := t.TempDir()
	pair, history := filepath.Join(dir, "pair.json"), filepath.Join(dir, "calls.json")
	writeLog(t, pair, `{"format":"koto/link/1","roles":[{"name":"a","source":"a.koto","peers":["b"]},{"name":"b","source":"b.koto","peers":["a"]}]}`)
	writeLog(t, filepath.Join(dir, "a.koto"), "protocol A { resource buffer frame; resource buffer spare; delegate frame; close; release spare; return (); }")
	writeLog(t, filepath.Join(dir, "b.koto"), "protocol B { accept buffer packet; close; release packet; return (); }")
	plan, _, err := link.PreparePorts(pair, 0)
	if err != nil {
		t.Fatal(err)
	}
	replay := func(slot, extra string) (link.PortReport, error) {
		t.Helper()
		log := fmt.Sprintf(`{"format":"koto/port-calls/1","manifest_sha256":%q,"roles":[
			{"name":"a","source_sha256":%q,"requests":[{"token":7,"generation":1,"loans":[%q]}],
			 "events":[{"kind":"admit","token":7,"generation":1},{"kind":"move","worker":0,"owner":0}%s]},
			{"name":"b","source_sha256":%q,"events":[]}]}`, plan.ManifestSHA256, plan.Sources["a"], slot, extra, plan.Sources["b"])
		writeLog(t, history, log)
		report, _, err := link.PreparePortCut(pair, history, 0)
		return report, err
	}
	for _, slot := range []string{"frame", "spare"} {
		report, err := replay(slot, "")
		if err != nil {
			t.Fatal(err)
		}
		next := report.Execution.Next[0]
		if next.Op != "delegate" || next.Ticket != 1 || next.Peer != "b" || next.CanCommit != (slot == "spare") {
			t.Fatal(slot, next)
		}
		_, err = replay(slot, `,{"kind":"poll","op":"delegate","peer":"b","worker":1,"control":"ok","progress":0,"ticket":1}`)
		if next.CanCommit != (err == nil) {
			t.Fatal(slot, next, err)
		}
	}
}

func TestPortHistoryMismatch(t *testing.T) {
	path := filepath.Join(t.TempDir(), "calls.json")
	log := portLog(t)
	for _, tc := range []struct{ old, replacement, want string }{
		// Rank 5 has the same returned move as rank 6. Both local logs
		// and even a comparison of their final results would pass.
		{`"control":"ok","value":6`, `"control":"ok","value":5`, "court event 0: expected rank 6 from player, got rank 5"},
		{`"value":2`, `"value":1`, "player event 8: expected rank 2 (Scout) from court, got rank 1 (Blue)"},
		{`"peer":"player"`, `"peer":"court"`, `court event 0: expected peer "player", got "court"`},
		{`"ticket":1`, `"ticket":2`, "ownership ticket"},
		{`"control":"wouldBlock"`, `"control":"wouldBlock","ticket":1`, "ownership ticket"},
		{`"op":"accept"`, `"op":"recv"`, "expected poll"},
		{`"more":false`, `"more":true`, "still borrowed"},
		{`"owner":0`, `"owner":1`, "retain the original"},
		{`"worker":1`, `"worker":0`, "stale worker"},
		{`"source_sha256": "`, `"source_sha256": "0`, "source digest"},
		{`"manifest_sha256": "`, `"manifest_sha256": "0`, "manifest digest"},
		{`"name": "court"`, `"name": "player"`, "participant"},
	} {
		bad := strings.Replace(log, tc.old, tc.replacement, 1)
		writeLog(t, path, bad)
		if _, _, err := link.PreparePortCut(portPair, path, 2); log == bad || err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("change %+v: %v", tc, err)
		}
	}
	writeLog(t, path, log)
	if _, _, err := link.PreparePortCut(portPair, path, 1); err == nil || !strings.Contains(err.Error(), "allowance exceeded") {
		t.Fatalf("move renewed retry allowance: %v", err)
	}
}

func TestPortReplay(t *testing.T) {
	requireLinkLean(t)
	path := filepath.Join(t.TempDir(), "calls.json")
	check := func(cert, want string) {
		t.Helper()
		_, err := verify.CheckPortLink(t.Context(), cert, portPair, path)
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), want)) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
	for _, cut := range [][2]int{{6, 2}, {8, 0}, {8, 5}, {10, 7}} {
		log := portPrefix(t, cut[0], cut[1])
		writeLog(t, path, log)
		report, cert, err := link.PreparePortCut(portPair, path, 2)
		if err != nil {
			t.Fatal(err)
		}
		check(cert, "")
		if cut == [2]int{6, 2} {
			check(strings.Replace(cert, `[⟨7,1⟩],false⟩`, `[],true⟩`, 1), "Cut.frontier")
			check(strings.Replace(cert, `(2,[⟨7,1⟩])`, `(5,[])`, 1), "Cut.windows")
			check(strings.Replace(cert, "relinquishRounds : List Nat := [0]", "relinquishRounds : List Nat := [1]", 1), "relinquishRounds")
		}
		if cut == [2]int{8, 5} {
			for _, wrong := range []string{"[]", "[0]", "[1]", "[3]"} {
				check(strings.Replace(cert, "relinquishRounds : List Nat := [2]", "relinquishRounds : List Nat := "+wrong, 1), "relinquishRounds")
			}
			for _, wrong := range []string{"[[0],[1],[0,1]]", "[[0,1]]", "[[0,1],[0,1],[]]"} {
				check(strings.Replace(cert, " := [[0,1],[0,1]]\n", " := "+wrong+"\n", 1), "Cut.checkRounds")
			}
		}
		if !report.Execution.Complete {
			continue
		}
		if report.Execution.Polls != 13 || report.Execution.Remaining != 0 || report.Bound != 30 {
			t.Fatal(report.Execution)
		}
		check(strings.Replace(cert, `⟨"accept",some 0,1⟩`, `⟨"accept",some 0,2⟩`, 1), "Cut.aligned")
		// Keep the logical transitions, positions and results intact but
		// omit the admission and completion. File replay must still fail.
		omitted := strings.NewReplacer("(.host (.admit ⟨7, 1⟩)),", "",
			"(.host (.cqe ⟨7, 1⟩ false)),", "", "issued := [⟨7, 1⟩]", "issued := []").Replace(cert)
		check(omitted, "event count differs")
		writeLog(t, path, log+"\n")
		check(cert, "protocol history bytes differ")
	}
}
