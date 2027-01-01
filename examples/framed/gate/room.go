// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package gate binds a player's visits to a recurring Koto role.
package gate

import "code.hybscloud.com/tempo"

// Event records a change observed by the room.
type Event uint8

const (
	JoinParty Event = iota
	LeaveParty
	OpenWindow
	CloseWindow
)

type membership bool

func (m membership) Observe() bool { return bool(m) }
func (m membership) Step(e Event) membership {
	switch e {
	case JoinParty:
		return true
	case LeaveParty:
		return false
	}
	return m
}

type window bool

func (w window) Observe() bool { return bool(w) }
func (w window) Step(e Event) window {
	switch e {
	case OpenWindow:
		return true
	case CloseWindow:
		return false
	}
	return w
}

// Room observes party membership and the entry window on the same event stream.
type Room = tempo.Product[membership, window, Event, bool, bool]

// NewRoom starts with the player outside the party and the entrance closed.
func NewRoom() Room { return tempo.Both(membership(false), window(false)) }

// Visit carries one snapshot from the room to the gate.
type Visit struct {
	foundKey bool
	mayEnter bool
}
