// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package beacon

import (
	"fmt"
	"os"
	"testing"

	"code.hybscloud.com/iox"
)

const (
	join = iota
	leave
	claim
	expire
)

const (
	accepted = iota
	refused
	award
	receipt
)

// The owner orders claims. Both send bits must settle before it admits
// another event. Disconnecting a client leaves this referee alive.
func TestRoom(t *testing.T) {
	var referee Referee
	var host Host
	var epoch uint64
	var clock deadline
	var log []byte
	play := func(command, seat, want uint8) {
		t.Helper()
		if clock.Observe() != (command == expire) {
			t.Fatal("clock and event disagree")
		}
		host = Host{input: command<<1 | seat, remaining: 3}
		for step := 0; step < 5; step++ {
			host.wait = true
			progress, done, err := referee.Step(&host)
			if progress != 0 || done || err != iox.ErrWouldBlock {
				t.Fatalf("pending poll %d: %d %t %v", step, progress, done, err)
			}
			host.wait = false
			progress, done, err = referee.Step(&host)
			if progress != 1 || done || err != nil {
				t.Fatalf("commit %d: %d %t %v", step, progress, done, err)
			}
			if step >= 3 && host.pending != (host.reply&1 != 0) {
				t.Fatal("pending verdict changed")
			}
		}
		if host.written != 2 || host.remaining != 0 || host.reply != want {
			t.Fatalf("epoch %d command %d seat %d got %d, expected %d", epoch, command, seat, host.reply, want)
		}
		log = append(log, host.input, host.reply)
	}
	for epoch = 0; epoch < 1000; epoch++ {
		clock = 2
		winner := uint8(epoch & 1)
		play(claim, winner, refused)
		play(join, 0, accepted)
		play(join, 1, accepted)
		play(leave, winner, accepted)
		play(claim, winner, refused)
		play(join, winner, accepted)
		clock = clock.Step(struct{}{})
		play(claim, winner, award)
		play(claim, 1-winner, refused)
		play(claim, winner, receipt)
		clock = clock.Step(struct{}{})
		play(expire, 0, accepted)
	}
	if err := os.WriteFile("turns.bin", log, 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d turns, %d awards", len(log)/2, epoch)
}

func TestPollingStorage(t *testing.T) {
	var r Referee
	var h Host
	n := testing.AllocsPerRun(1000, func() {
		h = Host{remaining: 3}
		for range 5 {
			if _, done, err := r.Step(&h); done || err != nil {
				panic(fmt.Sprint(done, err))
			}
		}
	})
	if n != 0 {
		t.Fatalf("%g allocations per repeated join", n)
	}
}
