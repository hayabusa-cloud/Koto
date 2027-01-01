// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package framed_test

import (
	"errors"
	"io"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/framed/gate"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/urex"
)

func TestGate(t *testing.T) {
	rt, policy, wire, player := connectSender(t)
	room := gate.NewRoom().Step(gate.JoinParty)
	sender, inbox := sess.New()
	h := gate.NewHost(inbox, wire.Frames, wire.Endpoint)
	var machine gate.Gate

	step := func(progress uint64, want error) {
		t.Helper()
		n, done, err := machine.Step(h)
		if n != progress || done || !errors.Is(err, want) {
			t.Fatalf("step returned (%d, %t, %v), want (%d, false, %v)", n, done, err, progress, want)
		}
	}
	enqueue := func(foundKey bool) {
		t.Helper()
		v := gate.NewVisit(room, foundKey)
		_, pending := takt.Step(kont.ExprPerform(sess.Send[gate.Visit]{Value: v}))
		if _, next, err := sess.Advance(sender, pending); err != nil || next != nil {
			t.Fatalf("visit was not delivered: %v", err)
		}
	}
	read := func(want byte) urex.Receipt {
		t.Helper()
		receipt := h.Receipt()
		waitForSettlement(t, rt, receipt, 1, nil)
		if err := player.SetReadDeadline(time.Now().Add(10 * time.Second)); err != nil {
			t.Fatal(err)
		}
		var frame [2]byte
		if _, err := io.ReadFull(player, frame[:]); err != nil {
			t.Fatal(err)
		}
		if frame != [2]byte{1, want} {
			t.Fatalf("frame %v, want length 1 and decision %d", frame, want)
		}
		return receipt
	}

	// The room opens and queues the next visit between the fields of the
	// first one. The saved permission must still come from the first visit.
	step(0, iox.ErrWouldBlock)
	step(0, iox.ErrWouldBlock)
	enqueue(true)
	step(1, nil) // foundKey
	room = room.Step(gate.OpenWindow)
	enqueue(false)
	step(1, nil) // mayEnter was false
	step(1, nil)
	first := read(0)

	// The first receipt still holds the only frame slot.
	step(1, nil) // foundKey
	step(1, nil) // mayEnter was true
	step(0, iox.ErrWouldBlock)
	room = room.Step(gate.CloseWindow)
	step(0, iox.ErrWouldBlock)
	if h.Receipt() != first {
		t.Fatal("a blocked reply replaced the outstanding receipt")
	}
	if err := first.Return(); err != nil {
		t.Fatal(err)
	}
	step(1, nil)
	if err := read(1).Return(); err != nil {
		t.Fatal(err)
	}

	// The window opens again. The previous visit spent the key.
	room = room.Step(gate.OpenWindow)
	enqueue(false)
	step(1, nil)
	step(1, nil)
	step(1, nil)
	if err := read(0).Return(); err != nil {
		t.Fatal(err)
	}
	if used := policy.Stats().Used; used.Records != 0 || used.Receipts != 0 {
		t.Fatalf("unreturned frame: %+v", used)
	}
	t.Log("replies: closed, open, closed. Two blocked reads, two blocked sends, three frames, no outstanding receipts.")
}
