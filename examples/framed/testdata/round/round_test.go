// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package framed_test

import (
	"encoding/json"
	"errors"
	"os"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/koto/custody"
	"code.hybscloud.com/koto/examples/framed"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/urex"
)

func TestRoundLive(t *testing.T) {
	rt, p, wire, peer := connectSender(t)
	sender, inbox := sess.New()
	h := &framed.RoundHost{Wire: wire, Input: inbox, Next: custody.Request{Token: 7, Generation: 1}}
	var m framed.Round
	type row map[string]any
	var events, requests, player, owner []row
	busy := [][]string{{}}
	// The record charge lasts until Return. Observe the backing blocks
	// directly, even after the peer has read the entire frame.
	recordOwner := func(e row) {
		owner = append(owner, e)
		held := []string{}
		if s, ok := wire.Receipt().Observe(); ok && !s.Released {
			held = append(held, "banner")
		}
		busy = append(busy, held)
	}
	var offers []int
	var counters []uint64
	released := func() uint64 {
		t.Helper()
		stats := p.Stats()
		if stats.Overflow {
			t.Fatal("provider counters overflowed")
		}
		return stats.ReleasedBlocks
	}
	identity := make(map[urex.Receipt]custody.Request)
	write := func(path string, value row) {
		t.Helper()
		b, err := json.MarshalIndent(value, "", "  ")
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, append(b, '\n'), 0600); err != nil {
			t.Fatal(err)
		}
	}
	save := func(phase string) {
		t.Helper()
		serverLog, playerLog := phase+".json", phase+".player.json"
		// Read the provider independently of the admission and terminal log.
		frame := row{"token": 7, "resource": "banner", "blocks_per_send": 2, "returned_blocks": append(counters, released())}
		write(serverLog, row{"events": events, "owner_events": owner, "busy": busy, "offers": offers, "requests": requests, "frame_slot": frame})
		write(playerLog, row{"events": player, "requests": []row{}})
		write(phase+".index.json", row{"format": "koto/role-calls/1", "traces": row{"server": serverLog, "player": playerLog}})
	}
	enqueue := func(again bool) {
		t.Helper()
		_, k := takt.Step(kont.ExprPerform(sess.Send[bool]{Value: again}))
		if _, next, err := sess.Advance(sender, k); err != nil || next != nil {
			t.Fatalf("input: %v", err)
		}
		player = append(player, row{"kind": "poll", "progress": 1, "control": "ok"})
	}
	receive := func(bit byte) {
		t.Helper()
		readFrame(t, peer, bit)
		player = append(player, row{"kind": "poll", "progress": payloadSize, "control": "ok", "value": bit == 1})
	}
	// Token 7 denotes our single frame slot. Each accepted send starts
	// a generation. A terminal here is a released provider receipt.
	poll := func(wantTag int, wantErr error, wantDone bool) {
		t.Helper()
		counters = append(counters, released())
		h.Tag = -1
		n, done, err := m.Step(h)
		if h.Tag != wantTag || !errors.Is(err, wantErr) || done != wantDone {
			t.Fatalf("poll: tag %d progress %d done %t err %v", h.Tag, n, done, err)
		}
		if err == nil && (h.Tag == 4 || h.Tag == 5) {
			q := h.Last
			if _, seen := identity[wire.Receipt()]; seen || q != h.Next {
				t.Fatal("reused receipt or wrong request identity")
			}
			identity[wire.Receipt()] = q
			requests = append(requests, row{"token": q.Token, "generation": q.Generation})
			recordOwner(row{"kind": "admit", "token": q.Token, "generation": q.Generation})
			h.Next.Generation++
		}
		obs := row{"kind": "poll", "progress": n, "control": "ok"}
		if iox.IsWouldBlock(err) {
			obs["control"] = "wouldBlock"
		} else if err != nil {
			t.Fatal(err)
		}
		if err == nil && h.Tag == 7 {
			obs["value"] = h.Bit
		}
		if err == nil && h.Tag == 9 {
			recordOwner(row{"kind": "release", "resource": "banner"})
		}
		offers = append(offers, h.Tag)
		events = append(events, obs)
	}
	settled := func(r urex.Receipt) {
		t.Helper()
		waitForSettlement(t, rt, r, payloadSize, nil)
		q := identity[r]
		recordOwner(row{"kind": "cqe", "token": q.Token, "generation": q.Generation, "more": false})
	}
	poll(5, nil, false)
	first := wire.Receipt()
	poll(7, iox.ErrWouldBlock, false)
	enqueue(true)
	poll(7, nil, false)
	poll(4, urex.ErrWouldBlock, false)
	if first != wire.Receipt() {
		t.Fatal("retry replaced the outstanding receipt")
	}
	save("turn")
	settled(first)
	receive(1)
	if err := first.Return(); err != nil {
		t.Fatal(err)
	}
	// The slot is free, so a repeated identity would otherwise send again.
	fresh, before := h.Next, p.Stats().Used
	h.Next = identity[first]
	if _, err := h.SendBool(false); err != custody.ErrIssued || wire.Receipt() != first || p.Stats().Used != before {
		t.Fatalf("replay after settlement: %v", err)
	}
	h.Next = fresh
	base := p.Stats().TargetsSettled
	poll(4, nil, false)
	second := wire.Receipt()
	enqueue(false)
	poll(7, nil, false)
	poll(8, nil, false)
	poll(9, urex.ErrWouldBlock, false)
	// Let the player read the last block before dispatching its completion.
	wait(t, rt, "header and first block", func() bool { return p.Stats().TargetsSettled >= base+2 })
	if n, err := rt.Ring().WaitExtended(nil); n != 0 || err != nil {
		t.Fatalf("flush final target: completions=%d, err=%v", n, err)
	}
	receive(0)
	_, k := takt.Step(kont.ExprPerform(sess.Close{}))
	if _, next, err := sess.Advance(sender, k); err != nil || next != nil {
		t.Fatalf("player close: %v", err)
	}
	player = append(player, row{"kind": "poll", "progress": 0, "control": "ok"})
	if s, ok := second.Observe(); !ok || s.Done || s.Released {
		t.Fatalf("before final dispatch: %+v, present=%t", s, ok)
	}
	save("waiting")
	settled(second)
	save("settled")
	poll(9, nil, true)
	checkClosed(t, second)
	if used := p.Stats().Used; used.Records != 0 || used.Receipts != 0 {
		t.Fatalf("retained: %+v", used)
	}
	save("done")
	t.Logf("offers=%v, %d frame generations, %d bytes each, zero receipts left", offers, len(requests), payloadSize)
}
