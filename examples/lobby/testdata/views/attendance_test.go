// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/tempo"
)

type attendanceCode struct {
	Labels [4][2]byte
	Next   [2][3]byte
}

// One immutable row per waiting state. The two indices after the
// last row publish a decision while the session owners finish play.
type attendance[Row [3]byte | [4]byte] struct {
	next  []Row
	state byte
}

type roundVerdict struct {
	known, start bool
}

var _ tempo.Residual[attendance[[3]byte], byte, roundVerdict] = attendance[[3]byte]{}

func (p attendance[Row]) Observe() roundVerdict {
	n := byte(len(p.next))
	return roundVerdict{known: p.state >= n, start: p.state == n+1}
}

func (p attendance[Row]) Step(symbol byte) attendance[Row] {
	if !p.Observe().known {
		p.state = p.next[p.state][symbol]
	}
	return p
}

func committedVote(t *testing.T, p participant, i, limit int) (int, bool) {
	t.Helper()
	if _, done, err := settledStep(p); err != nil || done || p.port.Committed() != i+1 {
		t.Fatalf("referee receive %d: done=%t, error=%v", i, done, err)
	}
	frame := p.port.Frames[i]
	digit, ok := strings.CutPrefix(frame.Peer, "table")
	if frame.Sent || !ok || len(digit) != 1 || digit[0] < '1' || int(digit[0]-'1') >= limit {
		t.Fatalf("unexpected vote %v", frame)
	}
	return int(digit[0] - '1'), frame.Value
}

func (c *attendanceCode) follow(t *testing.T, p participant, tables int) roundVerdict {
	t.Helper()
	m := attendance[[3]byte]{next: c.Next[:]}
	for i := range tables {
		table, yes := committedVote(t, p, i, len(c.Labels))
		if !m.Observe().known {
			// The host labels a committed receive. The observer sees only
			// this symbol, with no roster, receive index or end signal.
			m = m.Step(c.Labels[table][reportBit(yes)])
			if m.Observe().known != (!yes || table == 2) {
				t.Fatalf("wrong decision point at receive %d from table %d", i, table+1)
			}
		}
	}
	return m.Observe()
}

func TestParticipation(t *testing.T) {
	original := regionalNetwork(t)
	early := linkedBallot(t, "attendance-early.json", "attendance-early-link.json", 4)
	short := linkedBallot(t, "attendance-short.json", "attendance-short-link.json", 3)
	var code attendanceCode
	if err := readJSON("attendance.json", &code); err != nil {
		t.Fatal(err)
	}
	var absent []wire.Frame
	var messages, returns int
	for mask := range 256 {
		full := playBallot(t, original, mask, func(context.Context, map[string]participant) {})
		n, tables := early, 4
		if mask>>6 == 0 {
			n, tables = short, 3
		}
		var outcome roundVerdict
		played := playBallot(t, n, mask, func(_ context.Context, room map[string]participant) {
			outcome = code.follow(t, room["referee"], tables)
		})
		if !outcome.known || outcome.start != full["referee"].value {
			t.Fatalf("%08b: observer got %+v, original game returned %t", mask, outcome, full["referee"].value)
		}
		for name, got := range played {
			want := full[name]
			if name != "referee" && (got.value != want.value || !slices.Equal(got.frames, want.frames)) {
				t.Fatalf("%08b: %s got %+v, original game produced %+v", mask, name, got, want)
			}
			returns++
			for _, f := range got.frames {
				if f.Sent {
					messages++
				}
			}
		}

		// Six ready players and an unused invitation. Compare with eight
		// ready players under both receive orders.
		switch mask {
		case 63:
			absent = played["referee"].frames[:3]
		case 255:
			late := full["referee"].frames[:4]
			ordered := played["referee"].frames[:4]
			if !slices.Equal(absent, late[:3]) || slices.Equal(absent, ordered[:3]) || absent[2] != ordered[3] {
				t.Fatalf("unexpected evidence: short %v, original %v, early %v", absent, late, ordered)
			}
		}
	}
	if messages != 5760 || returns != 3136 {
		t.Fatalf("got %d game messages and %d returns", messages, returns)
	}
	t.Logf("256 paired rooms, 64 unused invitations, %d game messages, %d returns, no registration reports to the observer", messages, returns)
}
