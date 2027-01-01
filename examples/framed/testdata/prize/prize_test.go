// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed_test

import (
	"errors"
	"fmt"
	"io"
	"os"
	"strings"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/examples/framed"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/urex"
)

func TestPrize(t *testing.T) {
	game, err := framed.NewGame()
	if err != nil {
		t.Fatal(err)
	}
	var room framed.Room
	var marks []string
	var sequence [2]int
	// Attach each batch to the call that produced it. Token and slot
	// numbers are local to the player's resident runtime.
	frames := func() string {
		batch := "[" + strings.Join(urex.KotoEvents, ", ") + "]"
		urex.KotoEvents = nil
		return batch
	}
	drive := func(i int) {
		marks = append(marks, fmt.Sprintf(".drive %d %s", i, frames()))
	}
	var bid [2]func()
	var submit [2]func()
	var collect [2]func(byte)
	for i := range room.Bids {
		rt, policy, host, peer := connectSender(t)
		out, in := sess.New()
		room.Bids[i], room.Replies[i] = in, host
		bid[i] = func() {
			t.Helper()
			_, pending := takt.Step(kont.ExprPerform(sess.Send[bool]{Value: true}))
			if _, next, err := sess.Advance(out, pending); err != nil || next != nil {
				t.Fatalf("bid %d: %v", i, err)
			}
		}
		submit[i] = func() {
			t.Helper()
			wait(t, rt, "outstanding payload", func() bool { return urex.KotoPayloadLoan(host.Receipt()) })
			if n, err := rt.Ring().WaitExtended(nil); n != 0 || err != nil {
				t.Fatalf("flush payload %d: %d, %v", i, n, err)
			}
			drive(i)
		}
		collect[i] = func(want byte) {
			t.Helper()
			waitForSettlement(t, rt, host.Receipt(), 4, nil)
			if err := peer.SetReadDeadline(time.Now().Add(10 * time.Second)); err != nil {
				t.Fatal(err)
			}
			var frame [5]byte
			if _, err := io.ReadFull(peer, frame[:]); err != nil || frame != [5]byte{4, 0, 0, 0, want} {
				t.Fatalf("player %d received %v, expected %d: %v", i, frame, want, err)
			}
			if _, err := host.ReleasePayload(); err != nil {
				t.Fatal(err)
			}
			drive(i)
			if used := policy.Stats().Used; used.Records != 0 || used.Receipts != 0 {
				t.Fatalf("player %d retains a frame: %+v", i, used)
			}
		}
	}
	step := func(want error) {
		t.Helper()
		progress, done, err := game.Step(&room)
		if done || !errors.Is(err, want) {
			t.Fatalf("done=%t, err=%v, want a live service with %v", done, err, want)
		}
		control := ".ok"
		i := room.Seat
		if err != nil {
			control = ".wouldBlock"
		} else if room.Offer != 7 {
			urex.KotoStored(room.Replies[i].Receipt(), false, sequence[i], uint32(room.Offer-4))
			sequence[i]++
		}
		marks = append(marks, fmt.Sprintf(".poll ⟨%d, ⟨%d, %s⟩, %t⟩ %d %d %s",
			room.Offer, progress, control, room.Input, i, game.Position(), frames()))
	}
	change := func(want bool) {
		t.Helper()
		moved := game.Change()
		if moved != want {
			t.Fatalf("expected transfer=%t", want)
		}
		if len(urex.KotoEvents) != 0 {
			t.Fatal("rule change advanced an I/O owner")
		}
		marks = append(marks, fmt.Sprintf(".change %t %d", moved, game.Position()))
	}
	both := func() {
		t.Helper()
		for _, send := range bid {
			send()
			step(nil)
		}
	}

	// North bids. South's suspended receive crosses the change. The new
	// tie breaker makes the decision, which survives both refused moves.
	bid[0]()
	step(nil)
	step(iox.ErrWouldBlock)
	change(true)
	bid[1]()
	step(nil)
	change(false)
	step(nil)
	change(false)
	step(nil)
	var first [2]urex.Receipt
	for i, h := range room.Replies {
		submit[i]()
		first[i] = h.Receipt()
		if status, ok := first[i].Observe(); !ok || status.Done || status.Released {
			t.Fatalf("player %d missing pending receipt: %+v", i, status)
		}
	}

	// Both payloads have been submitted. Leave their completions for the
	// original owners while the service changes rules and starts cooldown.
	change(true)
	for _, ticket := range first {
		if err := ticket.Return(); !errors.Is(err, iox.ErrWouldBlock) {
			t.Fatalf("return during a loan: %v", err)
		}
	}
	both()
	step(iox.ErrWouldBlock)
	change(true)
	step(iox.ErrWouldBlock)
	for i, h := range room.Replies {
		if h.Receipt() != first[i] {
			t.Fatalf("worker replaced player %d's receipt", i)
		}
	}
	collect[0](0)
	step(nil)
	step(iox.ErrWouldBlock)
	change(true)
	collect[1](1)
	step(nil)
	collect[0](0)
	collect[1](0)

	// Cooldown has expired and North now wins a fresh tie.
	both()
	step(nil)
	step(nil)
	collect[0](1)
	collect[1](0)
	trace := "def play : List Mark := [\n  " + strings.Join(marks, ",\n  ") + "]\n"
	if err := os.WriteFile("prize.events", []byte(trace), 0600); err != nil {
		t.Fatal(err)
	}
	t.Log("awards: South, cooldown, North. Both owners settled all three receipts.")
}
