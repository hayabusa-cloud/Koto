// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// The lobby runs compiled participants over independent synchronous byte streams.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"slices"
	"sync"
	"sync/atomic"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/lobby/away"
	"code.hybscloud.com/koto/examples/lobby/internal/input"
	"code.hybscloud.com/koto/examples/lobby/ready"
	"code.hybscloud.com/koto/examples/lobby/referee"
	"code.hybscloud.com/koto/examples/lobby/table"
	"code.hybscloud.com/koto/examples/lobby/wire"
)

type role struct {
	Name   string
	Source string
	Peers  []string
}
type network struct {
	Format string
	Roles  []role
}
type program interface {
	Step(*wire.Port) (uint64, bool, bool, error)
}

func machine(source string) (program, error) {
	switch source {
	case "ready/role.koto":
		return new(ready.Role), nil
	case "away/role.koto":
		return new(away.Role), nil
	case "table/role.koto":
		return new(table.Role), nil
	case "referee/role.koto":
		return new(referee.Role), nil
	default:
		return nil, fmt.Errorf("no compiled machine for %q", source)
	}
}

type participant struct {
	name    string
	machine program
	port    *wire.Port
}
type result struct {
	name   string
	value  bool
	frames []wire.Frame
	moved  bool
	err    error
}

// A table transfers its machine and port after its first poll. A byte stream
// that yields after reading the ballot exposes a cut before its receipt.
func play(p participant, transfer, moved bool, done chan<- result) {
	for {
		_, value, finished, err := p.machine.Step(p.port)
		if iox.IsFailure(err) {
			done <- result{name: p.name, err: err}
			return
		}
		if finished {
			if !p.port.Finished() {
				err = fmt.Errorf("outstanding session or buffer")
			}
			done <- result{p.name, value, p.port.Frames, moved, err}
			return
		}
		if transfer {
			go play(p, false, true, done)
			return
		}
	}
}

type prediction struct {
	Format       string
	Participants []struct {
		Name            string
		Source          string
		SourceSHA256    string `json:"source_sha256"`
		InferredActions []int  `json:"inferred_actions"`
		Value           input.Value
	}
	Messages []struct {
		Sender, Recipient string
		Value             input.Value
	}
}
type expected struct {
	value           bool
	frames          []wire.Frame
	source          string
	sourceSHA256    string
	inferredActions []int
}

func (p prediction) endpoints() (map[string]expected, error) {
	if p.Format != "koto/link-result/1" {
		return nil, fmt.Errorf("expected koto link JSON")
	}
	out := make(map[string]expected)
	for _, r := range p.Participants {
		if _, dup := out[r.Name]; dup {
			return nil, fmt.Errorf("duplicate participant %q in prediction", r.Name)
		}
		result, ok := r.Value.AsBool()
		if !ok {
			return nil, fmt.Errorf("expected a Boolean result for %q", r.Name)
		}
		out[r.Name] = expected{
			value: result, source: r.Source, sourceSHA256: r.SourceSHA256,
			inferredActions: r.InferredActions,
		}
	}
	for _, m := range p.Messages {
		ballot, ok := m.Value.AsBool()
		if !ok {
			return nil, fmt.Errorf("expected a Boolean ballot from %q to %q", m.Sender, m.Recipient)
		}
		tx, from := out[m.Sender]
		rx, to := out[m.Recipient]
		if !from || !to || m.Sender == m.Recipient {
			return nil, fmt.Errorf("invalid predicted wire %s -> %s", m.Sender, m.Recipient)
		}
		tx.frames = append(tx.frames, wire.Frame{Peer: m.Recipient, Sent: true, Value: ballot})
		rx.frames = append(rx.frames, wire.Frame{Peer: m.Sender, Value: ballot})
		out[m.Sender], out[m.Recipient] = tx, rx
	}
	return out, nil
}

type stats struct {
	Participants, Messages, Handoffs int
	Decision                         bool
}

type roomStreams map[[2]string]io.ReadWriteCloser

func (pipes roomStreams) close() {
	for _, p := range pipes {
		p.Close()
	}
}

func (pipes roomStreams) route(ctx context.Context, r role, transport string, receipts bool) ([]wire.StreamPeer, error) {
	peers := make([]wire.StreamPeer, 0, len(r.Peers))
	for _, peer := range r.Peers {
		if peer == r.Name {
			return nil, fmt.Errorf("self peer at %s", r.Name)
		}
		key := [2]string{r.Name, peer}
		if pipes[key] == nil {
			left, right, err := streams(ctx, transport)
			if err != nil {
				return nil, err
			}
			pipes[key], pipes[[2]string{peer, r.Name}] = left, right
		}
		peers = append(peers, wire.StreamPeer{Name: peer, Conn: pipes[key], Receipt: receipts, OneShot: transport == "sess"})
	}
	return peers, nil
}

func room(ctx context.Context, n network, transport string, transfer, loseReply bool, predicted map[string]expected, calls []roleCalls, install func(string) (program, error)) (stats, error) {
	var stats stats
	if n.Format != "koto/link/1" || len(n.Roles) == 0 {
		return stats, fmt.Errorf("invalid network")
	}
	if predicted != nil && len(predicted) != len(n.Roles) {
		return stats, fmt.Errorf("prediction has a different participant count")
	}
	pipes := make(roomStreams)
	defer pipes.close()
	players := make([]participant, 0, len(n.Roles))
	names := make(map[string]int)
	var marks *atomic.Uint64
	if calls != nil {
		marks = new(atomic.Uint64)
	}
	decision := true
	for i, r := range n.Roles {
		if _, duplicate := names[r.Name]; duplicate || r.Name == "" {
			return stats, fmt.Errorf("missing or duplicate role %q", r.Name)
		}
		names[r.Name] = i
		m, err := install(r.Source)
		if err != nil {
			return stats, err
		}
		if r.Source == "away/role.koto" {
			decision = false
		}
		receipts := transport == "tcp" || transport == "sess" || transport == "receipt-cuts"
		route, err := pipes.route(ctx, r, transport, receipts)
		if err != nil {
			return stats, err
		}
		port := wire.NewStreams(route)
		if calls != nil {
			port.RecordCalls(&calls[i].CallLog, marks)
		}
		players = append(players, participant{r.Name, m, port})
	}
	for pair := range pipes {
		if _, ok := names[pair[1]]; !ok {
			return stats, fmt.Errorf("unknown peer %s", pair[1])
		}
	}
	stop := context.AfterFunc(ctx, pipes.close)
	defer stop()
	out := make(chan result, len(players))
	for i, p := range players {
		tableMove := transfer && n.Roles[i].Source == "table/role.koto"
		if tableMove && loseReply {
			go playWithLostReply(p, out)
		} else {
			go play(p, tableMove, false, out)
		}
	}
	var first error
	commitments := 0
	for range players {
		r := <-out
		if calls != nil {
			calls[names[r.name]].Result = r.value
		}
		if r.err == nil && r.value != decision {
			r.err = fmt.Errorf("decision %t, expected %t", r.value, decision)
		}
		if r.err == nil && predicted != nil {
			e, ok := predicted[r.name]
			if !ok || e.value != r.value || !slices.Equal(e.frames, r.frames) {
				r.err = fmt.Errorf("wire peer, direction, value or return disagrees with checked projection")
			}
		}
		if r.err != nil && first == nil {
			first = fmt.Errorf("%s: %w", r.name, r.err)
			pipes.close()
		}
		stats.Participants++
		commitments += len(r.frames)
		if r.moved {
			stats.Handoffs++
		}
	}
	if ctx.Err() != nil {
		return stats, ctx.Err()
	}
	stats.Messages, stats.Decision = commitments/2, decision
	if transport == "receipt-cuts" && first == nil {
		var ballots, receipts int
		for _, pipe := range pipes {
			s := pipe.(*receiptCuts)
			ballots += s.ballots
			receipts += s.receipts
		}
		if ballots != stats.Messages || receipts != stats.Messages {
			return stats, fmt.Errorf("%d committed messages, %d ballot writes, %d receipt writes", stats.Messages, ballots, receipts)
		}
	}
	return stats, first
}

func run(ctx context.Context, n network, rooms int, transport string, move, loseReply bool, expected map[string]expected, history *callHistory) (stats, error) {
	if rooms <= 0 {
		return stats{}, fmt.Errorf("rooms must be positive")
	}
	if loseReply && !move {
		return stats{}, fmt.Errorf("lost-reply recovery requires handoff")
	}
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	var wg sync.WaitGroup
	var mu sync.Mutex
	var total stats
	var first error
	for i := range rooms {
		wg.Go(func() {
			var calls []roleCalls
			if history != nil {
				calls = history.Rooms[i]
			}
			s, err := room(ctx, n, transport, move, loseReply, expected, calls, machine)
			mu.Lock()
			defer mu.Unlock()
			if err != nil && first == nil {
				first = err
				cancel()
			}
			total.Participants += s.Participants
			total.Messages += s.Messages
			total.Handoffs += s.Handoffs
			total.Decision = s.Decision
		})
	}
	wg.Wait()
	return total, first
}

func readJSON(path string, target any) error {
	b, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	return input.Decode(path, b, target)
}

// The checked history already contains each endpoint's peers in local order.
// Resolve its route once, before opening streams or starting rooms.
func readNetwork(path string, predicted map[string]expected) (network, error) {
	var manifest struct {
		Format string
		Roles  []struct {
			Name, Source string
			Peers        []*string
		}
	}
	if err := readJSON(path, &manifest); err != nil {
		return network{}, err
	}
	var installed map[string]string
	if predicted != nil {
		var err error
		installed, err = installedSources()
		if err != nil {
			return network{}, err
		}
	}
	n := network{Format: manifest.Format}
	for _, r := range manifest.Roles {
		e, found := predicted[r.Name]
		if predicted != nil && !found {
			return network{}, fmt.Errorf("missing %q in link result", r.Name)
		}
		source := sourceReference(r.Source)
		if found {
			var err error
			source, err = e.machineSource(r.Source, installed)
			if err != nil {
				return network{}, fmt.Errorf("role %q: %w", r.Name, err)
			}
		}
		hints := r.Peers
		if hints == nil {
			if !found {
				return network{}, fmt.Errorf("role %q needs a checked link result (-expect) to resolve its peers", r.Name)
			}
			hints = make([]*string, len(e.frames))
		}
		if found && len(hints) != len(e.frames) {
			return network{}, fmt.Errorf("role %q has %d slots but link result has %d", r.Name, len(hints), len(e.frames))
		}
		peers := make([]string, len(hints))
		for j, hint := range hints {
			switch {
			case hint == nil && !found:
				return network{}, fmt.Errorf("role %q action %d needs a checked link result (-expect)", r.Name, j+1)
			case hint == nil && !slices.Contains(e.inferredActions, j+1):
				return network{}, fmt.Errorf("role %q action %d: link result did not infer this peer; rerun koto link on this manifest", r.Name, j+1)
			case hint == nil:
				peers[j] = e.frames[j].Peer
			case *hint == "" || (found && *hint != e.frames[j].Peer):
				return network{}, fmt.Errorf("role %q action %d: invalid peer hint %q", r.Name, j+1, *hint)
			default:
				peers[j] = *hint
			}
		}
		n.Roles = append(n.Roles, role{r.Name, source, peers})
	}
	return n, nil
}

func main() {
	transport := flag.String("transport", "pipe", "stream transport: pipe, tcp, receipt-cuts (yield after each TCP byte), or sess (build with -tags=koto_sess)")
	netPath := flag.String("network", "split.json", "wired lobby manifest")
	proofPath := flag.String("expect", "", "compare per-role frames and returns with koto link JSON")
	callsPath := flag.String("record-calls", "", "write completed host polls for independent koto link -calls replay")
	rooms := flag.Int("rooms", 1, "number of simultaneous rooms")
	move := flag.Bool("handoff", true, "transfer active tables after their first poll")
	lose := flag.Bool("lose-reply", false, "lose the first table poll acknowledgment and retry its spent ticket after handoff")
	timeout := flag.Duration("timeout", 30*time.Second, "combined execution timeout")
	flag.Parse()
	fail := func(err error) {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	var predictions map[string]expected
	if *proofPath != "" {
		var p prediction
		if err := readJSON(*proofPath, &p); err != nil {
			fail(err)
		}
		var err error
		predictions, err = p.endpoints()
		if err != nil {
			fail(err)
		}
	}
	n, err := readNetwork(*netPath, predictions)
	if err != nil {
		fail(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var history *callHistory
	if *callsPath != "" {
		history, err = newHistory(n, *rooms)
		if err != nil {
			fail(err)
		}
	}
	total, err := run(ctx, n, *rooms, *transport, *move, *lose, predictions, history)
	if err != nil {
		fail(err)
	}
	if history != nil {
		data, err := json.Marshal(history)
		if err != nil {
			fail(err)
		}
		if err := os.WriteFile(*callsPath, data, 0600); err != nil {
			fail(err)
		}
	}
	fmt.Printf("rooms=%d participants=%d messages=%d handoffs=%d all_ready=%t\n", *rooms, total.Participants, total.Messages, total.Handoffs, total.Decision)
}
