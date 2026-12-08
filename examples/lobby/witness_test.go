// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess && koto_peer

package main

import (
	"context"
	"fmt"
	"io"
	"slices"
	"testing"
	"time"

	"code.hybscloud.com/koto/examples/lobby/referee"
	"code.hybscloud.com/koto/examples/lobby/wire"
	"code.hybscloud.com/koto/examples/lobby/witness"
)

func TestSynthesizedPeer(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	left, right, err := sessionPair(ctx)
	if err != nil {
		t.Fatal(err)
	}
	defer left.Close()
	defer right.Close()
	port := func(conn io.ReadWriter, peer string) *wire.Port {
		return wire.NewStreams(slices.Repeat([]wire.StreamPeer{{Name: peer, Conn: conn, Receipt: true}}, 4))
	}
	server, client := port(left, "ballots"), port(right, "referee")
	finished := make(chan error, 1)
	go func() {
		var role referee.Role
		for {
			_, verdict, done, err := role.Step(server)
			if err != nil {
				cancel()
				finished <- err
				return
			}
			if done {
				if verdict {
					err = fmt.Errorf("referee returned true for a split vote")
				}
				finished <- err
				return
			}
		}
	}()
	var ballots witness.Role
	for {
		_, done, err := ballots.Step(client)
		if err != nil {
			t.Fatal(err)
		}
		if done {
			break
		}
	}
	if err := <-finished; err != nil {
		t.Fatal(err)
	}
	want := []bool{true, false, false, false}
	if len(server.Frames) != len(want) || len(client.Frames) != len(want) {
		t.Fatalf("referee and peer frames %v, %v", server.Frames, client.Frames)
	}
	for i, value := range want {
		s, p := server.Frames[i], client.Frames[i]
		if s.Sent != (i >= 2) || p.Sent == s.Sent || s.Value != value || p.Value != value {
			t.Fatalf("exchange %d: referee %v, peer %v", i, s, p)
		}
	}
	if !server.Finished() || client.Committed() != 5 {
		t.Fatal("expected four exchanges, both closes and the referee ballot release")
	}
	// The test harness owns the peer port's buffer outside the generated role.
	if _, err := client.ReleaseBallot(); err != nil || !client.Finished() {
		t.Fatalf("release peer host buffer: %v", err)
	}
}
