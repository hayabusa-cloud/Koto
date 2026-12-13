// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

// FIFOReport keeps enqueue and dequeue separate, including their payloads.
type FIFOReport struct {
	Format       string          `json:"format"`
	Participants []Result        `json:"participants"`
	Minimum      int             `json:"minimum_uniform_capacity"`
	Turns        []Turn          `json:"turns"`
	Proof        verify.Evidence `json:"proof"`
}

type Turn struct {
	Actor     string      `json:"actor"`
	Operation string      `json:"operation"`
	Peer      string      `json:"peer,omitempty"`
	Value     *lang.Value `json:"value,omitempty"`
}

type fifoTurn struct {
	actor, peer int
	operation   string
	value       lang.Value
}

type fifoRun struct {
	turns   []fifoTurn
	returns []lang.Value
	stalled string
	demands []slotDemand
	pending int
	unread  route
}

type route = [2]int

type slotDemand struct {
	edge  route
	slots int
}

// PrepareFIFO finds the smallest uniform width at which every role can
// return with drained queues. Independent kernel replay checks both bounds.
func PrepareFIFO(path string) (FIFOReport, string, error) {
	net, err := load(path)
	if err != nil {
		return FIFOReport{}, "", err
	}
	high, best, blocked, err := net.minimumFIFO()
	if err != nil {
		return FIFOReport{}, "", err
	}
	report := FIFOReport{Format: "koto/fifo-link-result/1", Minimum: high,
		Participants: net.results(best.returns), Turns: make([]Turn, 0, len(best.turns))}
	for _, event := range best.turns {
		turn := Turn{Actor: net.roles[event.actor].Name, Operation: event.operation}
		if event.peer >= 0 {
			turn.Peer = net.roles[event.peer].Name
			turn.Value = &event.value
		}
		report.Turns = append(report.Turns, turn)
	}
	return report, fifoCertificate(net, high, best, blocked, nil), nil
}

func (net network) minimumFIFO() (int, fifoRun, fifoRun, error) {
	high := 0
	for _, e := range net.endpoints {
		high = max(high, len(e.peers))
	}
	best := net.fifo(func(route) int { return high })
	if best.stalled != "" {
		return 0, fifoRun{}, fifoRun{}, fmt.Errorf("FIFO link at width %d: %s", high, best.stalled)
	}
	low := -1
	var blocked fifoRun
	for high-low > 1 {
		middle := low + (high-low)/2
		attempt := net.fifo(func(route) int { return middle })
		if attempt.stalled == "" {
			high, best = middle, attempt
		} else {
			low, blocked = middle, attempt
		}
	}
	return high, best, blocked, nil
}

type fifoState struct {
	roles  []cursor
	queues map[route][]lang.Value
}

func (net network) startFIFO() fifoState {
	roles := make([]cursor, len(net.endpoints))
	for i, e := range net.endpoints {
		roles[i] = cursor{e.tree, e.peers}
	}
	return fifoState{roles: roles, queues: make(map[route][]lang.Value)}
}

func (s fifoState) clone() fifoState {
	q := make(map[route][]lang.Value, len(s.queues))
	for edge, values := range s.queues {
		q[edge] = slices.Clone(values)
	}
	return fifoState{roles: slices.Clone(s.roles), queues: q}
}

// A successful turn advances one role. A failed attempt leaves the cut intact.
func (s fifoState) step(actor int, capacity func(route) int) (fifoTurn, bool) {
	c := &s.roles[actor]
	node := c.node
	if node.Kind == "return" {
		return fifoTurn{}, false
	}
	event := fifoTurn{actor: actor, peer: -1, operation: "local"}
	next := node.Next
	switch action := node.Action; action.Kind {
	case "send":
		peer := c.peers[0]
		edge := route{actor, peer}
		if len(s.queues[edge]) >= capacity(edge) {
			return fifoTurn{}, false
		}
		s.queues[edge] = append(s.queues[edge], action.Value)
		event.peer, event.operation, event.value = peer, "send", action.Value
		c.peers = c.peers[1:]
	case "recv":
		peer := c.peers[0]
		edge := route{peer, actor}
		q := s.queues[edge]
		if len(q) == 0 || q[0].Type != action.Payload {
			return fifoTurn{}, false
		}
		event.peer, event.operation, event.value = peer, "receive", q[0]
		s.queues[edge] = q[1:]
		c.peers = c.peers[1:]
		if node.Kind == "receive" && !event.value.Bool {
			next = node.No
		}
	}
	c.node = next
	return event, true
}

// runWithin consumes the supplied local budgets and stops once every
// enabled role is at its limit. Each successful turn advances one endpoint.
func (s fifoState) runWithin(capacity func(route) int, left map[int]int) []fifoTurn {
	var turns []fifoTurn
	for {
		before := len(turns)
		for actor := range s.roles {
			remaining, limited := left[actor]
			if limited && remaining == 0 {
				continue
			}
			if event, ok := s.step(actor, capacity); ok {
				turns = append(turns, event)
				if limited {
					left[actor]--
				}
			}
		}
		if len(turns) == before {
			return turns
		}
	}
}

func (net network) fifo(capacity func(route) int) fifoRun {
	state := net.startFIFO()
	result := fifoRun{turns: state.runWithin(capacity, nil), pending: -1}
	var waits []string
	for i, c := range state.roles {
		if c.node.Kind == "return" {
			continue
		}
		result.pending = i
		peer := c.peers[0]
		waits = append(waits, fmt.Sprintf("%s %s %s", net.roles[i].Name, c.node.Action.Kind, net.roles[peer].Name))
		if c.node.Action.Kind == "send" {
			key := route{i, peer}
			result.demands = append(result.demands, slotDemand{key, len(state.queues[key]) + 1})
		}
	}
	if len(waits) != 0 {
		result.stalled = "no enabled FIFO turn: " + strings.Join(waits, ", ")
		return result
	}
	for _, event := range result.turns {
		key := route{event.actor, event.peer}
		if event.operation == "send" && len(state.queues[key]) != 0 {
			result.unread = key
			result.stalled = fmt.Sprintf("undelivered message from %s to %s",
				net.roles[event.actor].Name, net.roles[event.peer].Name)
			return result
		}
	}
	result.returns = make([]lang.Value, len(state.roles))
	for i, c := range state.roles {
		result.returns[i] = c.node.Value
	}
	return result
}
