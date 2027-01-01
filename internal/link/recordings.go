// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"os"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

type Recording struct {
	Input
	TraceSHA256 string           `json:"trace_sha256"`
	Commits     int              `json:"commits"`
	Execution   trace.RoleResult `json:"execution"`
}

type PendingBits struct {
	DirectedRoute
	Bits []bool `json:"bits"`
}

type RecordedReport struct {
	Format       string          `json:"format"`
	Manifest     string          `json:"manifest_sha256"`
	Calls        string          `json:"calls_sha256"`
	Delivery     string          `json:"delivery"`
	Participants []Recording     `json:"participants"`
	Messages     []Message       `json:"messages,omitempty"`
	Minimum      *int            `json:"minimum_uniform_capacity,omitempty"`
	Turns        []Turn          `json:"turns,omitempty"`
	Pending      []PendingBits   `json:"in_flight"`
	Proof        verify.Evidence `json:"proof"`
	Conflict     string          `json:"-"`
}

// PrepareRecordings reconstructs a logical cut. Each participant supplies
// an independent trace from entry. The files need no common clock.
func PrepareRecordings(path, index string, buffered bool) (RecordedReport, string, error) {
	net, roles, err := recurringRoutes(path, false)
	if err != nil {
		return RecordedReport{}, "", err
	}
	var input struct {
		Format string            `json:"format"`
		Traces map[string]string `json:"traces"`
	}
	raw, err := readJSON(index, &input)
	if err != nil {
		return RecordedReport{}, "", err
	}
	if input.Format != "koto/role-calls/1" || len(input.Traces) != len(roles) {
		return RecordedReport{}, "", fmt.Errorf("expected koto/role-calls/1 with one trace per role")
	}
	for _, decl := range net.roles {
		if input.Traces[decl.Name] == "" {
			return RecordedReport{}, "", fmt.Errorf("missing trace for role %q", decl.Name)
		}
	}
	result := RecordedReport{Format: "koto/role-cut/1", Manifest: verify.Digest(net.manifest),
		Calls: verify.Digest(raw), Pending: []PendingBits{}}
	for i, role := range roles {
		decl := net.roles[i]
		data, err := os.ReadFile(relativeTo(index, input.Traces[decl.Name]))
		if err != nil {
			return RecordedReport{}, "", err
		}
		log, err := trace.CheckMember(role, data, i)
		if err != nil {
			return RecordedReport{}, "", fmt.Errorf("trace for role %q: %w", decl.Name, err)
		}
		result.Participants = append(result.Participants, Recording{
			Input{decl.Name, decl.Source, net.endpoints[i].hash}, verify.Digest(data), len(log.Committed), log,
		})
	}
	var proof strings.Builder
	writeSamples(&proof, net, roles, result.Participants)
	cut := net.recordedNetwork(result.Participants)
	if buffered {
		cut.recordedFIFO(&proof, &result)
	} else {
		cut.recordedRendezvous(&proof, &result)
	}
	writeReplay(&proof, net.manifest, raw)
	return result, proof.String(), nil
}

// Replay sends with their actual values and receive slots with their
// actual peers. The scheduler supplies each incoming bit. Comparing it
// afterwards also catches a wrong bit on a locally valid branch.
func (net network) recordedNetwork(logs []Recording) network {
	cut := network{roles: net.roles, endpoints: make([]endpoint, len(logs))}
	for i, log := range logs {
		word := net.endpoints[i]
		ep := &cut.endpoints[i]
		ep.peers = make([]int, log.Commits)
		ep.tree = &lang.Tree{Kind: "return", Value: lang.Value{Type: lang.Unit}}
		for j := log.Commits - 1; j >= 0; j-- {
			at := j % len(word.peers)
			ep.peers[j] = word.peers[at]
			action := lang.Action{Kind: "recv", Payload: lang.Bool}
			if word.Session[at].Send {
				action = lang.Action{Kind: "send", Value: lang.Value{Type: lang.Bool, Bool: log.Execution.Committed[j]}}
			}
			ep.tree = &lang.Tree{Kind: "action", Action: action, Next: ep.tree}
		}
	}
	return cut
}

func (r *RecordedReport) checkBit(i, peer, at int, bit bool) {
	log := r.Participants[i]
	if want := log.Execution.Committed[at]; want != bit && r.Conflict == "" {
		r.Conflict = fmt.Sprintf("role %q commit %d records %t from %q, whose matching send carries %t",
			log.Name, at+1, want, r.Participants[peer].Name, bit)
	}
}

func (net network) recordedRendezvous(b *strings.Builder, r *RecordedReport) {
	r.Delivery = "rendezvous"
	moves, _, err := schedule(net.endpoints, net.roles)
	at := make([]int, len(net.roles))
	for _, m := range moves {
		from, to := m.sender, m.recipient
		r.checkBit(to, from, at[to], m.value.Bool)
		at[from]++
		at[to]++
		r.Messages = append(r.Messages, Message{net.roles[from].Name, net.roles[to].Name, m.value})
	}
	if err != nil && r.Conflict == "" {
		r.Conflict = err.Error()
	}
	writeRendezvous(b, moves, r.Conflict == "")
}

type recordedRun struct {
	width   int
	turns   []fifoTurn
	queues  map[route][]lang.Value
	blocked int
}

func (net network) replayAt(width int) recordedRun {
	s := net.startFIFO()
	turns := s.runWithin(func(route) int { return width }, nil)
	for i, c := range s.roles {
		if c.node.Kind != "return" {
			return recordedRun{width, turns, s.queues, i}
		}
	}
	return recordedRun{width, turns, s.queues, -1}
}

// One participant can never enqueue more than its own number of commits.
// Unlike a closed session, a valid prefix can end with a nonempty queue.
func (net network) recordedFIFO(b *strings.Builder, r *RecordedReport) {
	r.Delivery = "fifo"
	upper := 0
	for _, ep := range net.endpoints {
		upper = max(upper, len(ep.peers))
	}
	best := net.replayAt(upper)
	at := make([]int, len(net.roles))
	for _, turn := range best.turns {
		if turn.operation == "receive" {
			r.checkBit(turn.actor, turn.peer, at[turn.actor], turn.value.Bool)
		}
		at[turn.actor]++
	}
	if i := best.blocked; i >= 0 && r.Conflict == "" {
		peer := net.endpoints[i].peers[at[i]]
		r.Conflict = fmt.Sprintf("no FIFO order can deliver commit %d of %q from %q", at[i]+1, net.roles[i].Name, net.roles[peer].Name)
	}
	if r.Conflict != "" {
		writeImpossible(b, best)
		return
	}
	low := -1
	var smaller recordedRun
	for best.width-low > 1 {
		candidate := net.replayAt(low + (best.width-low)/2)
		if candidate.blocked < 0 {
			best = candidate
		} else {
			low, smaller = candidate.width, candidate
		}
	}
	r.Minimum = new(best.width)
	writeBuffered(b, best, smaller)
	// Emit each nonempty queue once in first-send order, both in
	// the JSON report and in the proposition checked by the kernel.
	for _, e := range best.turns {
		from, to := net.roles[e.actor].Name, net.roles[e.peer].Name
		r.Turns = append(r.Turns, Turn{from, e.operation, to, new(e.value)})
		edge := route{e.actor, e.peer}
		q := best.queues[edge]
		if e.operation != "send" || len(q) == 0 {
			continue
		}
		bits := make([]bool, len(q))
		for j, v := range q {
			bits[j] = v.Bool
		}
		r.Pending = append(r.Pending, PendingBits{DirectedRoute{from, to}, bits})
		writeQueue(b, edge, q)
		delete(best.queues, edge)
	}
	finishBuffered(b)
}
