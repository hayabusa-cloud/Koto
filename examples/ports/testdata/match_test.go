// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package ports

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/custody"
)

type record map[string]any

type call struct {
	Role, Action, Peer string
	Token              int
}

type report struct {
	Manifest  string `json:"manifest_sha256"`
	Sources   map[string]string
	Schedule  []call
	Execution struct {
		Held []struct {
			Role            string
			RelinquishRound int `json:"relinquish_round"`
		}
		Rounds     [][]string
		Complete   bool
		LoanLimits []record `json:"loan_limits"`
	}
}

func save(t *testing.T, file string, v any) {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(file, b, 0600); err != nil {
		t.Fatal(err)
	}
}

func link(t *testing.T, withHistory bool) report {
	t.Helper()
	args := []string{"link", "-protocol", "-timeout", "15m"}
	if withHistory {
		args = append(args, "-calls", "calls.json")
	}
	cmd := exec.CommandContext(t.Context(), "koto", append(args, "match.json")...)
	cmd.Stderr = os.Stderr
	data, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	var result report
	if err := json.Unmarshal(data, &result); err != nil {
		t.Fatal(err)
	}
	return result
}

type participant struct {
	name   string
	host   *Table
	step   func() (uint64, uint32, bool, error)
	worker int
	calls  []call
	events []record
}

func (p *participant) commit(t *testing.T) {
	t.Helper()
	if len(p.calls) == 0 {
		t.Fatal("scheduled after return", p.name)
	}
	a := p.calls[0]
	op, _, _ := strings.Cut(a.Action, ".")
	n, v, done, err := p.step()
	p.calls = p.calls[1:]
	if err != nil || done != (len(p.calls) == 0) || done && v != 2 {
		t.Fatalf("%s %s: rank=%d done=%t err=%v", p.name, op, v, done, err)
	}
	e := record{"kind": "poll", "worker": p.worker, "op": op, "control": "ok", "progress": n}
	if a.Peer != "" {
		e["peer"] = a.Peer
	}
	if a.Token != 0 {
		e["ticket"] = a.Token
	}
	switch a.Action {
	case "send.Event.frame":
		p.events = append(p.events, record{"kind": "admit", "token": 7, "generation": 1})
		e["value"] = p.host.event
	case "recv.Event":
		e["value"] = p.host.event
	case "send.Move.packet", "recv.Move":
		e["value"] = p.host.reply
	}
	p.events = append(p.events, e)
}

func (p *participant) settle(t *testing.T) {
	t.Helper()
	if !p.host.loan.Settle() {
		t.Fatal(p.name, "lost frame")
	}
	p.events = append(p.events, record{"kind": "cqe", "token": 7, "generation": 1, "more": false})
}

const courts = 8

func TestMatch(t *testing.T) {
	var roster []record
	for i := range courts {
		a, b := fmt.Sprintf("player%d", i), fmt.Sprintf("court%d", i)
		roster = append(roster,
			record{"name": a, "source": "player.koto", "peers": []string{b, b, b}},
			record{"name": b, "source": "court.koto", "peers": []string{a, a, a}})
	}
	save(t, "match.json", record{"format": "koto/link/1", "roles": roster})
	plan := link(t, false)
	t.Run("wait", func(t *testing.T) { play(t, plan, false) })
	t.Run("start-early", func(t *testing.T) { play(t, plan, true) })
}

// Each table has one serial I/O owner. The linker sees only the roster,
// the local protocols and each participant's record of the game.
func play(t *testing.T, plan report, early bool) {
	var roles []*participant
	var players [courts]custody.Worker[Player, Table, *Player]
	byName := make(map[string]*participant)
	for i := range courts {
		h := new(Table)
		a, b := fmt.Sprintf("player%d", i), fmt.Sprintf("court%d", i)
		players[i] = custody.Start[Player](h)
		court := custody.Start[Court](h)
		p := &participant{name: a, host: h, step: players[i].Step, events: []record{}}
		q := &participant{name: b, host: h, step: court.Step, events: []record{}}
		roles = append(roles, p, q)
		byName[a], byName[b] = p, q
	}
	for _, a := range plan.Schedule {
		if !strings.HasPrefix(a.Action, "return.") {
			p := byName[a.Role]
			p.calls = append(p.calls, a)
		}
	}
	for i := range courts {
		p := roles[2*i]
		p.commit(t) // acquire
		p.commit(t) // publish and lend the frame
		if i%2 == 0 {
			p.settle(t)
		} else {
			next, ok := players[i].Move(p.host)
			if !ok {
				t.Fatal("cannot hand off player", i)
			}
			if _, _, _, err := p.step(); err != custody.ErrWorker {
				t.Fatal("previous worker still active", p.name)
			}
			p.events = append(p.events, record{"kind": "move", "worker": 0, "owner": 0})
			p.worker, p.step = 1, next.Step
		}
	}
	advance := func(loans int, want ...int) {
		t.Helper()
		var logs []record
		for i, p := range roles {
			row := record{"name": p.name, "source_sha256": plan.Sources[p.name], "events": p.events}
			if i%2 == 0 {
				row["requests"] = []record{{"token": 7, "generation": 1, "loans": []string{"frame"}}}
			}
			logs = append(logs, row)
		}
		history := record{"format": "koto/port-calls/1", "manifest_sha256": plan.Manifest, "roles": logs}
		save(t, "calls.json", history)
		r := link(t, true).Execution
		if loans > 0 {
			// Save this cut for the proof about all possible new loans.
			save(t, "early.json", history)
			if len(r.Held) != courts {
				t.Fatalf("expected one frame per player, got %v", r.Held)
			}
			for i, frame := range r.Held {
				// Even tables settled before the cut. Odd tables changed workers.
				if frame.Role != roles[2*i].name || frame.RelinquishRound != 1-i%2 {
					t.Fatalf("unexpected delegation at table %d: %+v", i, frame)
				}
			}
		}
		var widths []int
		for _, round := range r.Rounds {
			widths = append(widths, len(round))
		}
		t.Logf("loans=%d rounds=%v complete=%t", len(r.LoanLimits), widths, r.Complete)
		if !slices.Equal(widths, want) || r.Complete != (len(want) == 0) || len(r.LoanLimits) != loans {
			t.Fatalf("want %d loans and rounds %v", loans, want)
		}
		for _, round := range r.Rounds {
			// Exercise an order different from the one in the report.
			for _, name := range slices.Backward(round) {
				byName[name].commit(t)
			}
		}
	}
	if early {
		advance(4, 12, 4, 4, 8, 8)
	}
	for i := 1; i < courts; i += 2 {
		roles[2*i].settle(t)
	}
	// Both schedules still owe five rounds. The four delayed tables
	// determine the depth even though they no longer owe the first read.
	if early {
		advance(0, 4, 4, 4, 8, 8)
	} else {
		advance(0, 16, 8, 8, 16, 16)
	}
	advance(0)
	for i := range courts {
		fresh, ok := roles[2*i].host.cell.Acquire(1, 0)
		if !ok {
			t.Fatal("unreleased frame", i)
		}
		if _, ok := fresh.Release(); !ok {
			t.Fatal("cannot release reused frame", i)
		}
	}
}
