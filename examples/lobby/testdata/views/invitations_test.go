// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"testing"

	"code.hybscloud.com/tempo"
)

// One installation decision for each possible fourth vote. The
// residual can wait for a reply without owning any of the game ports.
type invitation [2]bool

type installation struct {
	known, install bool
}

var _ tempo.Residual[invitation, bool, installation] = invitation{}

func (p invitation) Observe() installation {
	return installation{known: p[0] == p[1], install: p[0] && p[1]}
}

func (p invitation) Step(full bool) invitation {
	b := p[0]
	if full {
		b = p[1]
	}
	return invitation{b, b}
}

type noticeTable struct {
	Registration bool
	Letters      [4]byte
	Rows         [2][3][4]invitation
}

// Table three learns only its own vote and, for the policies that
// require it, whether anyone used the fourth invitation.
func (r *noticeTable) letter(full, registered bool) byte {
	i := reportBit(full) << 1
	if r.Registration && registered {
		i++
	}
	return r.Letters[i]
}

// Compare the original referee with the request on raw player choices.
// This oracle runs outside the installer.
func agrees(mask, mode int) bool {
	west := tableFull(mask, 0) || tableFull(mask, 1)
	east := tableFull(mask, 2) || tableFull(mask, 3)
	return (mask == 255) == (mode == 1 && west && east)
}

// Hold the western players fixed. Consider every way to fill the east
// that can produce the same mandatory message. A different verdict
// means silence cannot yet authorize a decision.
func needsReply(policy, mask, mode int, letter func(bool, bool) byte) bool {
	got := letter(tableFull(mask, 2), mask>>6 != 0)
	for east := range 16 {
		if policy&(1<<(east>>2)) == 0 {
			continue
		}
		other := mask&15 | east<<4
		if letter(tableFull(other, 2), other>>6 != 0) == got && agrees(mask, mode) != agrees(other, mode) {
			return true
		}
	}
	return false
}

func reportBit(full bool) byte {
	if full {
		return 1
	}
	return 0
}

func TestOptionalReports(t *testing.T) {
	n := regionalNetwork(t)
	var region reportTables
	var tables [16]noticeTable
	if err := readJSON("reports.json", &region); err != nil {
		t.Fatal(err)
	}
	if err := readJSON("notices.json", &tables); err != nil {
		t.Fatal(err)
	}
	onlyVote := func(full, _ bool) byte { return reportBit(full) }
	var rooms, registrations, replies, confirmations, empty int
	for policy := 1; policy < len(tables); policy++ {
		r := &tables[policy]
		for mask := range 256 {
			pair := mask >> 6
			if policy&(1<<pair) == 0 {
				continue
			}
			for mode := range 2 {
				// Without a registration fact an always reachable registrar
				// must also be able to confirm an unused invitation.
				if needsReply(policy, mask, mode, onlyVote) {
					confirmations++
					if pair == 0 {
						empty++
					}
				}
				wait := needsReply(policy, mask, mode, r.letter)
				registered := false
				if r.Registration {
					registrations++
					registered = pair != 0
				}
				regionalRoom(t, n, mask, mode, agrees(mask, mode), func(ctx context.Context, room map[string]participant) bool {
					west := publish(t, ctx, region.Left, room["table1"], room["table2"])
					east := reportByte(t, ctx, r.letter(tableReady(t, room["table3"]), registered))
					p := r.Rows[mode][west][east]
					first := p.Observe()
					if first.known == wait {
						t.Fatalf("policy %04b players %08b mode %d: row %v, need reply %t", policy, mask, mode, p, wait)
					}
					if first.known {
						return first.install
					}
					if pair == 0 {
						t.Fatal("waiting for an unused invitation")
					}
					replies++
					vote := reportByte(t, ctx, reportBit(tableReady(t, room["table4"])))
					last := p.Step(vote == 1).Observe()
					if !last.known {
						t.Fatal("no decision after the fourth vote")
					}
					return last.install
				})
				rooms++
			}
		}
	}
	t.Logf("%d rooms, %d registration reads, %d mandatory reports, %d fourth votes, %d game messages",
		rooms, registrations, 2*rooms, replies, 24*rooms)
	t.Logf("third vote alone needs %d confirmations, including %d unused invitations", confirmations, empty)
	if rooms != 4096 || registrations != 1536 || replies != 322 || confirmations != 437 || empty != 92 {
		t.Fatal("unexpected invitation costs")
	}
}
