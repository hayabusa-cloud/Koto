// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"math/bits"
	"testing"

	"code.hybscloud.com/tempo"
)

type ballotNotice bool

const (
	withdrawNotice ballotNotice = false
	reviewNotice   ballotNotice = true
)

// This ballot schema has seven reviews. Slot zero means no withdrawal.
type reviewHistory struct{ reviews, slot uint8 }

func (h reviewHistory) Observe() uint8 { return h.slot }

func (h reviewHistory) Step(n ballotNotice) reviewHistory {
	if n == reviewNotice {
		h.reviews++
	} else if h.slot == 0 {
		h.slot = h.reviews + 1
	}
	return h
}

func afterNotices[R tempo.Residual[R, E, O], E, O any](h R, events []E) R {
	for _, event := range events {
		h = h.Step(event)
	}
	return h
}

func combineSlots(leftReviews, left, right uint8) uint8 {
	if left != 0 || right == 0 {
		return left
	}
	return leftReviews + right
}

func ballotNotices(mask uint8) []ballotNotice {
	var events []ballotNotice
	for pos := range 8 {
		if mask&(1<<pos) != 0 {
			events = append(events, withdrawNotice, withdrawNotice)
		}
		if pos < 7 {
			events = append(events, reviewNotice)
		}
	}
	return events
}

func TestWithdrawalReceiptAtEveryCut(t *testing.T) {
	for mask := range 256 {
		events := ballotNotices(uint8(mask))
		var want uint8
		if mask != 0 {
			want = uint8(bits.TrailingZeros8(uint8(mask))) + 1
		}
		whole := afterNotices(reviewHistory{}, events)
		if whole.reviews != 7 || whole.Observe() != want {
			t.Fatalf("mask %02x produced %+v, want slot %d", mask, whole, want)
		}
		var leftReviews uint8
		for cut := 0; cut <= len(events); cut++ {
			left := afterNotices(reviewHistory{}, events[:cut]).Observe()
			right := afterNotices(reviewHistory{}, events[cut:]).Observe()
			if got := combineSlots(leftReviews, left, right); got != want {
				t.Fatalf("mask %02x cut %d produced slot %d, want %d", mask, cut, got, want)
			}
			if cut < len(events) && events[cut] == reviewNotice {
				leftReviews++
			}
		}
	}
}

// The combined schedule fits in the nine low bits. At the shared gap,
// withdrawal after the last left review and before the first right review
// set the same bit.
func appendMenu(leftReviews uint8, left, right uint16) uint16 {
	if right == 0 {
		return 0
	}
	early := left &^ 1
	if left&1 == 0 {
		return early
	}
	return early | (right & 1) | ((right &^ 1) << leftReviews)
}

func TestSequentialMenusAtEveryCut(t *testing.T) {
	for n := range 8 {
		for left := range uint16(1 << (n + 2)) {
			for right := range uint16(1 << (7 - n + 2)) {
				var want uint16
				for i := range uint8(n + 2) {
					for j := range uint8(7 - n + 2) {
						if left&(1<<i) != 0 && right&(1<<j) != 0 {
							want |= 1 << combineSlots(uint8(n), i, j)
						}
					}
				}
				if got := appendMenu(uint8(n), left, right); got != want {
					t.Fatalf("cut %d, menus %x and %x produced %x, want %x", n, left, right, got, want)
				}
			}
		}
	}
}
