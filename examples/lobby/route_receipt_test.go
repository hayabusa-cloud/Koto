// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"math/bits"
	"strings"
	"testing"
)

// The first six reviews coincide. The seven gaps before the final question
// are shared. A withdrawal after movement or score belongs to that route.
const (
	sharedBits = 7
	routeCodes = 5632
	routeTests = 28
)

type ballotRoute struct {
	shared, ending, reach uint8
}

// Evaluate the source alternatives. Each set bit admits one path, possibly
// containing repeated withdrawals. The temporal residual locates its first.
func reviewRoute(menu uint16) (r ballotRoute) {
	for gap := range 9 {
		if menu&(1<<gap) == 0 {
			continue
		}
		slot := afterNotices(reviewHistory{}, ballotNotices(uint8(1<<gap))).Observe()
		switch slot {
		case 0:
			r.ending |= 2
			r.reach = 9
		case 8:
			r.ending |= 1
			r.reach = max(r.reach, slot)
		default:
			r.shared |= 1 << (slot - 1)
			r.reach = max(r.reach, slot)
		}
	}
	return r
}

type routeReport struct {
	shared uint8
	ending [2]uint8 // final withdrawal and ordinary return
	reach  [2]uint8 // zero absent, 1..8 first withdrawal, 9 ordinary return
}

func joinRoutes(m, s ballotRoute) routeReport {
	return routeReport{m.shared | s.shared, [2]uint8{m.ending, s.ending}, [2]uint8{m.reach, s.reach}}
}

func (r routeReport) allows(q int) bool {
	if r.reach == [2]uint8{} {
		return false
	}
	switch {
	case q == 0:
		return true
	case q < 8:
		return r.shared&(1<<(q-1)) == 0
	case q < 10:
		return r.ending[q-8]&1 == 0
	case q < 12:
		return r.ending[q-10]&2 == 0
	default:
		return int(r.reach[(q-12)/8]) <= (q-12)%8
	}
}

// Each prefix set has sixteen default cases. Every remaining case names one
// member of that set and one of eight ways the two route horizons differ.
func (r routeReport) encode() uint16 {
	m, s := r.ending[0], r.ending[1]
	left, right := r.reach[0], r.reach[1]
	var slot, tag uint8
	switch {
	case m > 0 && s == 0 && right > 0:
		slot, tag = right, m-1
	case s > 0 && m == 0 && left > 0:
		slot, tag = left, s+2
	case m == 0 && s == 0 && left != right:
		slot, tag = min(left, right), 6
		if right > left {
			tag = 7
		}
		if slot == 0 {
			slot = max(left, right)
		}
	default:
		return uint16(r.shared)<<4 | uint16(m<<2|s)
	}
	j := slot - 1
	below := uint8(1<<j) - 1
	rest := (r.shared & below) | ((r.shared >> 1) &^ below)
	return 2048 + (uint16(j)*64+uint16(rest))*8 + uint16(tag)
}

func decodeRoute(code uint16) (r routeReport, ok bool) {
	if code >= routeCodes {
		return r, false
	}
	if code < 2048 {
		r.shared = uint8(code >> 4)
		r.ending = [2]uint8{uint8(code>>2) & 3, uint8(code) & 3}
		if r.ending == [2]uint8{} {
			top := uint8(bits.Len8(r.shared))
			r.reach = [2]uint8{top, top}
		}
	} else {
		n := (code - 2048) / 8
		j, rest := uint8(n/64), uint8(n%64)
		below := uint8(1<<j) - 1
		r.shared = (rest & below) | 1<<j | ((rest &^ below) << 1)
		slot, tag := j+1, uint8(code%8)
		switch {
		case tag < 3:
			r.ending[0], r.reach[1] = tag+1, slot
		case tag < 6:
			r.ending[1], r.reach[0] = tag-2, slot
		default:
			top := uint8(bits.Len8(r.shared))
			if slot == top {
				slot = 0
			}
			r.reach[tag-6], r.reach[7-tag] = top, slot
		}
	}
	for i, e := range r.ending {
		if e != 0 {
			r.reach[i] = uint8(7 + bits.Len8(e))
		}
	}
	return r, true
}

func (r routeReport) answers() (v uint32) {
	for q := range routeTests {
		if r.allows(q) {
			v |= 1 << q
		}
	}
	return v
}

// An independent evaluator runs the 27 word queries directly on literal
// paths. Bit zero is the identity installation. A compulsory ballot refuses all.
func refusedWord(w string) uint32 {
	m, s := "rrrrrrM", "rrrrrrS"
	prefix, _, withdrawn := strings.Cut(w, "!")
	var ref uint32
	for i, p := range []string{"", "r", "rr", "rrr", "rrrr", "rrrrr", "rrrrrr", m, s} {
		if withdrawn && prefix == p {
			ref |= 1 << (i + 1)
		}
	}
	for side, r := range []string{m, s} {
		if w == r {
			ref |= 1 << (10 + side)
		}
		for i := 0; i <= len(r); i++ {
			if rest, ok := strings.CutPrefix(w, r[:i]); ok && strings.ReplaceAll(rest, "!", "") == r[i:] {
				ref |= 1 << (12 + 8*side + i)
			}
		}
	}
	return ref
}

func TestRouteReceiptAlphabet(t *testing.T) {
	var parts [512]ballotRoute
	var refuses [2][512]uint32
	for mask := range parts {
		parts[mask] = reviewRoute(uint16(mask))
		for side, route := range []string{"rrrrrrM", "rrrrrrS"} {
			for slot := range 9 {
				if mask&(1<<slot) != 0 {
					w := route
					if slot <= len(route) {
						w = route[:slot] + "!" + route[slot:]
					}
					refuses[side][mask] |= refusedWord(w)
				}
			}
		}
	}
	observations := make(map[uint32]uint16)
	var used [routeCodes]bool
	for m, left := range parts {
		for s, right := range parts {
			report := joinRoutes(left, right)
			code := report.encode()
			got, valid := decodeRoute(code)
			want := uint32(1<<routeTests-1) &^ (refuses[0][m] | refuses[1][s])
			if m|s == 0 {
				want = 0
			}
			if !valid || got != report || got.answers() != want {
				t.Fatalf("menus %d,%d yielded %d, report %+v, want answers %x", m, s, code, got, want)
			}
			if old, found := observations[want]; found && old != code {
				t.Fatalf("answers %x have two receipts %d and %d", want, old, code)
			}
			observations[want], used[code] = code, true
		}
	}
	for code, present := range used {
		if !present {
			t.Fatalf("unrealized report %d", code)
		}
	}
	if len(observations) != routeCodes {
		t.Fatalf("found %d distinct answer vectors", len(observations))
	}
	if _, valid := decodeRoute(routeCodes); valid {
		t.Fatal("accepted an unused receipt")
	}
	t.Logf("raw menus=%d observable classes=%d fixed-width bits=%d", len(parts)*len(parts), len(observations), bits.Len16(routeCodes-1))
}
