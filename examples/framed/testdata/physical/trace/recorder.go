// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Test-only observations of one serialized owner. The generated role's
// receipt is observed independently of the provider's FIFO insertion.
package urex

import (
	"encoding/binary"
	"fmt"
	"strings"
)

var KotoEvents []string
var changes []string

// Identify the purpose at the call site, independently of the amount
// the provider actually charged. The two are compared by Lean.
var claims = make(map[Reservation]string)

func (p *policyState) kotoReserve(use string, e Endpoint, amount Resources, control bool) (Reservation, error) {
	r, err := p.reserve(e, amount, control)
	if err == nil {
		claims[r] = use
		recordChange(r, e, use, true)
	}
	return r, err
}

func returned(r Reservation, e Endpoint) {
	use, ok := claims[r]
	if !ok {
		panic("return of an unobserved ticket")
	}
	delete(claims, r)
	recordChange(r, e, use, false)
}

func KotoTrace(name string) string {
	if len(claims) != 0 {
		panic("outstanding reservations")
	}
	history := "def " + name + " : Trace := [\n  " + strings.Join(KotoEvents, ",\n  ") + "]\n" +
		"def " + name + "Claims : List Change := [\n  " + strings.Join(changes, ",\n  ") + "]\n"
	KotoEvents, changes = nil, nil
	return history
}

// The event count locates a booking just before its borrow and a return
// just after its debit. Recount the provider's live tickets independently.
func recordChange(r Reservation, ep Endpoint, use string, booked bool) {
	p := r.ledger
	counts := make([]int, len(p.slots))
	var tickets, controls int
	var ordinary, control Resources
	for i, claim := range p.claims {
		if !claim.live {
			continue
		}
		kind, ok := claims[Reservation{p, i, claim.generation}]
		if !ok || claim.control != (kind == "control") {
			panic("unobserved reservation or wrong pool")
		}
		tickets++
		e := claim.endpoint
		if p.lookup(e) == nil || claim.generation == 0 {
			panic("reservation has no live resident")
		}
		counts[e.slot]++
		if claim.control {
			controls++
			control = control.add(claim.amount)
		} else {
			ordinary = ordinary.add(claim.amount)
		}
	}
	for i, n := range counts {
		if n != p.slots[i].claims {
			panic("resident claim count disagrees with the ticket pool")
		}
	}
	if tickets != len(claims) || ordinary != p.used || control != p.controlUsed ||
		!ordinary.fits(p.budget.sub(p.controlReserve)) || !control.fits(p.controlReserve) {
		panic("reservation charges disagree with the owner budget")
	}
	changes = append(changes, fmt.Sprintf("⟨%d,%t,.%s,⟨(%d,%d),%d,%d⟩,⟨%d,%d,%d,%d,%d,%d,%d,%d,%d,%d⟩⟩",
		len(KotoEvents), booked, use, ep.slot, ep.generation, r.slot, r.generation,
		tickets-controls, controls, ordinary.Bytes, ordinary.Blocks, ordinary.Records, ordinary.Spans,
		ordinary.Requests, control.Requests, ordinary.Receipts, ordinary.Waiters))
}

// Read the endpoint from the connection map before the first send.
func KotoLane(e Endpoint) string {
	if e.owner == nil || e.owner.lookup(e) == nil {
		panic("unknown endpoint")
	}
	return fmt.Sprintf("(%d,%d)", e.slot, e.generation)
}

// Keep equality and reuse visible without exporting process-local tokens.
var tokens = make(map[uint64]int)

func tokenID(token uint64) int {
	if id, ok := tokens[token]; ok {
		return id
	}
	id := len(tokens)
	tokens[token] = id
	return id
}

func observe(c *framedConn, i int, format string, args ...any) {
	r := &c.records[i]
	e := c.endpoint
	a := r.charge
	if e.owner != a.ledger || !a.ledger.claims[a.slot].live ||
		a.ledger.claims[a.slot].generation != a.generation ||
		a.ledger.claims[a.slot].endpoint != e || a.ledger.claims[a.slot].amount.Receipts != 1 {
		panic("receipt has no matching live reservation")
	}
	KotoEvents = append(KotoEvents, fmt.Sprintf("(⟨%d,%d,%d,%d,%d,%d⟩, %s)",
		e.slot, e.generation, i, r.generation, a.slot, a.generation, fmt.Sprintf(format, args...)))
}

func queued(c *framedConn, i int) {
	r := &c.records[i]
	if r.phase != frameQueued || r.length != 4 || c.tail != i {
		panic("expected a queued word")
	}
	observe(c, i, ".queued %d", binary.BigEndian.Uint32(c.blocks[r.blocks[0]][:4]))
}

func KotoStored(r Receipt, retry bool, index int, word uint32) {
	c, x := r.accepted.lookup(frameQueued)
	if x == nil {
		panic("expected the admitted receipt at the owner")
	}
	observe(c, r.accepted.slot, ".stored %t %d %d", retry, index, word)
}

// Stop on this receipt's payload submission, before the next owner poll.
func KotoPayloadLoan(r Receipt) bool {
	_, x := r.accepted.lookup(frameQueued)
	return x != nil && x.host && x.offset == x.headerLen
}

func notice(c *framedConn, i int) {
	r := &c.records[i]
	if !r.result.Done || r.result.Released != (r.phase == frameReceipt) {
		panic("inconsistent terminal report")
	}
	observe(c, i, ".notice %d %t %t", r.result.Written, r.result.Err != nil, r.result.Released)
}

func beforeReturn(c *framedConn, i int) func() {
	r := &c.records[i]
	if !r.result.Done || !r.result.Released || r.host || r.count != 0 {
		panic("early receipt return")
	}
	observe(c, i, ".debit")
	a := r.charge
	before := a.ledger.used.Receipts
	return func() {
		if a.ledger.claims[a.slot].live || a.ledger.used.Receipts != before-1 ||
			c.records[i].phase != 0 || c.record != i {
			panic("receipt return did not debit the ticket and restore the record")
		}
	}
}
