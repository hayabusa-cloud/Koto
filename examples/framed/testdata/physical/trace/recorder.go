// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Test-only observations of one serialized owner. The player test checks
// the owner-side receipt independently of the provider's FIFO insertion.
package urex

import (
	"encoding/binary"
	"fmt"
)

var KotoEvents []string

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

func KotoStored(r Receipt, index int, word uint32) {
	c, x := r.accepted.lookup(frameQueued)
	if x == nil {
		panic("expected the admitted receipt at the owner")
	}
	observe(c, r.accepted.slot, ".stored %d %d", index, word)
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
