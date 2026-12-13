// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"testing"
	"time"

	"code.hybscloud.com/tempo"
)

// The low bits are the three movable tables' absence flags. The upper
// digit is 0 (fixed table ready), 1 (away) or 2 (ask if needed).
// Zero means all tables ready. States contain no port or session.
type roster byte

type exchange struct {
	slot  uint8
	donor roster
}

type verdict struct {
	known bool
	delay bool
}

var _ tempo.Residual[roster, exchange, verdict] = roster(0)

// Records 0 through 13 keep table 4 in the low bit. Record 14
// combines absence masks 1110 and 1111, so that vote is unknown.
func startRoster(record byte) roster {
	fixed := record & 1
	if record == 14 {
		fixed = 2
	}
	return roster(fixed<<3 | record>>1)
}

func (r roster) Step(e exchange) roster {
	bit := roster(4 >> e.slot)
	return r&^bit | e.donor&bit
}

func (r roster) Observe() verdict {
	if r == 16 {
		return verdict{}
	}
	return verdict{known: true, delay: r != 0}
}

// Only an undecided plan needs a report. Without a separate reporting
// channel, leave the four queued votes for the original referee.
func (v verdict) permitsDelay(reportAbsence func() bool) bool {
	if v.known {
		return v.delay
	}
	return reportAbsence != nil && reportAbsence()
}

// Lean's tables serve as the reference for all three Go operations.
type planner struct {
	Start   [15]roster
	Moves   [3][24][24]roster
	Observe [24]*bool
}

func (m *planner) check(t *testing.T) {
	t.Helper()
	for record, want := range m.Start {
		if got := startRoster(byte(record)); got != want {
			t.Fatalf("record %d: got initial state %d, want %d", record, got, want)
		}
	}
	for i, v := range m.Observe {
		got := roster(i).Observe()
		if got.known != (v != nil) || got.permitsDelay(nil) != (v != nil && *v) {
			t.Fatalf("state %d: unexpected decision without a report: %+v", i, got)
		}
		for _, absent := range [...]bool{false, true} {
			want, queries := absent, 1
			if v != nil {
				want, queries = *v, 0
			}
			asked := 0
			delay := got.permitsDelay(func() bool {
				asked++
				return absent
			})
			if delay != want || asked != queries {
				t.Fatalf("state %d, absent=%t: delay=%t, queries=%d, want %t and %d", i, absent, delay, asked, want, queries)
			}
		}
		for slot := range m.Moves {
			for j, want := range m.Moves[slot][i] {
				if next := roster(i).Step(exchange{uint8(slot), roster(j)}); next != want {
					t.Fatalf("slot %d, host %d, donor %d: got %d, want %d", slot, i, j, next, want)
				}
			}
		}
	}
}

func TestReplanning(t *testing.T) {
	n := regionalNetwork(t)
	var c reservations
	var m planner
	if err := readJSON("plans.json", &c); err != nil {
		t.Fatal(err)
	}
	if err := readJSON("machine.json", &m); err != nil {
		t.Fatal(err)
	}
	m.check(t)
	var asked, delayed, unassisted int
	for mask := range 256 {
		// The host has no players at its three movable tables. Its
		// record hides whether the last two players are both ready.
		ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
		host := startRoster(reportByte(t, ctx, c.save(mask&0xc0)))
		donor := startRoster(reportByte(t, ctx, c.save(mask|0xc0)))
		cancel()
		for slot := range uint8(3) {
			host = host.Step(exchange{slot, donor})
		}
		decision := host.Observe()
		if regionalRoom(t, n, mask, 0, mask != 255, func(ctx context.Context, room map[string]participant) bool {
			return decision.permitsDelay(func() bool {
				asked++
				var absent byte
				if !tableReady(t, room["table4"]) {
					absent = 1
				}
				return reportByte(t, ctx, absent) == 1
			})
		}) {
			delayed++
		}

		// Replay the same plan without the extra channel. Only a missing
		// player at one of the three movable tables can justify a delay.
		if regionalRoom(t, n, mask, 0, mask&0x3f != 0x3f, func(context.Context, map[string]participant) bool {
			return decision.permitsDelay(nil)
		}) {
			unassisted++
		}
	}
	if asked != 4 || delayed != 255 || unassisted != 252 {
		t.Fatalf("got %d queries, %d delays with reports and %d without", asked, delayed, unassisted)
	}
	t.Log("15 records, 24 observations, 1728 transitions, 512 rooms, 12288 game messages, 6656 returns")
	t.Logf("%d queries, %d delays with reports, %d without", asked, delayed, unassisted)
}
