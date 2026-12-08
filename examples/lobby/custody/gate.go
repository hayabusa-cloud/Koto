// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package custody serializes one resident endpoint and its physical loan
// registry while workers can lose replies or change. Only the owner grants
// tickets. Callbacks execute in the same critical section as the ticket test.
package custody

import (
	"errors"
	"math"
	"sync"
)

type Outcome uint8

const (
	Applied Outcome = iota + 1
	Stale
	Refused
)

// Gate starts with ticket zero assigned to the initial worker. A Gate and
// the state its callbacks access must survive the workers they replace.
type Gate struct {
	mu     sync.Mutex
	ticket uint64
}

var exhausted = errors.New("worker ticket exhausted")

// Take revokes old tickets and captures the reached state at the same cut.
func (g *Gate) Take(snapshot func()) (uint64, error) {
	g.mu.Lock()
	defer g.mu.Unlock()
	if g.ticket == math.MaxUint64 {
		return 0, exhausted
	}
	g.ticket++
	snapshot()
	return g.ticket, nil
}

// Host records a correlated physical event independently of the worker.
func (g *Gate) Host(record func()) {
	g.mu.Lock()
	defer g.mu.Unlock()
	record()
}

// Poll spends a current ticket when step accepts an observation, including a
// noncommitting poll. A callback returning false must have performed no effect.
// Only an accepted proposal receives the next ticket.
func (g *Gate) Poll(ticket uint64, step func() bool) (uint64, Outcome, error) {
	g.mu.Lock()
	defer g.mu.Unlock()
	switch {
	case ticket < g.ticket:
		return 0, Stale, nil
	case ticket > g.ticket:
		return 0, 0, errors.New("worker ticket has not been issued")
	case g.ticket == math.MaxUint64:
		return 0, 0, exhausted
	case !step():
		return ticket, Refused, nil
	default:
		g.ticket++
		return g.ticket, Applied, nil
	}
}
