// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"encoding/json"
	"net"
	"os"
	"strings"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/framed/award"
	"code.hybscloud.com/urex"
)

type awardSend struct {
	Role, Peer, Action string
	Position           int
	PeerCode           uint32 `json:"peer_code"`
	Exchange           uint32
	OutputIndex        *uint32 `json:"output_index"`
}

// Each player receives one award. Resolve both sends once, from the same
// link report the clients use to bind their connections.
func tableAwards(t *testing.T) (awardSend, awardSend) {
	t.Helper()
	data, err := os.ReadFile("round-schedule.json")
	if err != nil {
		t.Fatal(err)
	}
	var plan struct{ Schedule []awardSend }
	if err := json.Unmarshal(data, &plan); err != nil {
		t.Fatal(err)
	}
	sends := make(map[string]awardSend)
	for _, s := range plan.Schedule {
		if s.Role == "table" && strings.HasPrefix(s.Action, "send.") {
			sends[s.Peer] = s
		}
	}
	first, second := sends["north"], sends["south"]
	if first.OutputIndex == nil || second.OutputIndex == nil {
		t.Fatal("missing table output", sends)
	}
	return first, second
}

// Exercise only the exported API. Change workers after each poll, including
// a blocked receive, an accepted send, and the terminal release.
func TestService(t *testing.T) {
	first, second := tableAwards(t)
	peer, index := first.PeerCode, *first.OutputIndex
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	south, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer south.Close()
	var a *net.TCPConn
	addresses := map[string]string{"north": "listen://127.0.0.1:0", "south": south.Addr().String()}
	s, w, err := award.Open(ctx, addresses, func(address string) error {
		// Reuse the map for the next round before Open dials south.
		clear(addresses)
		dest, err := net.ResolveTCPAddr("tcp4", address)
		if err != nil {
			return err
		}
		a, err = net.DialTCP("tcp4", nil, dest)
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
	defer a.Close()
	defer func() {
		if err := s.Shutdown(); err != nil {
			t.Error(err)
		}
		if _, ok := w.Drive(1); ok {
			t.Error("grant survived shutdown")
		}
		if _, err := s.Replace(w); err != urex.ErrClosed {
			t.Error("replacement after shutdown", err)
		}
	}()
	b, err := south.AcceptTCP()
	if err != nil {
		t.Fatal(err)
	}
	defer b.Close()
	until, _ := ctx.Deadline()
	for _, c := range []*net.TCPConn{a, b} {
		if err := c.SetDeadline(until); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := (award.Session{}).Replace(w); err != urex.ErrClosed {
		t.Fatal("accepted an unrelated owner", err)
	}
	if err := s.Settle(); err != urex.ErrInvalidParam {
		t.Fatal("premature settlement", err)
	}
	poll := func() {
		t.Helper()
		if err := ctx.Err(); err != nil {
			t.Fatal(err)
		}
		if err := s.Poll(); err != nil && err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
	}
	committed := 0
	for n := uint64(1); ; n++ {
		report, ok := w.Drive(n)
		if !ok || report.Failed || report.Number != n {
			t.Fatal(n, report, s.Poll())
		}
		old := w
		w, err = s.Replace(old)
		if err != nil {
			t.Fatal(err)
		}
		if _, ok := old.Drive(n); ok || old.Retry(peer, index) != urex.ErrClosed {
			t.Fatal("old grant retained authority")
		}
		if _, err := s.Replace(old); err != urex.ErrClosed {
			t.Fatal("duplicate move", err)
		}
		if replay, ok := w.Drive(n); !ok || replay != report {
			t.Fatal("lost reply", report, replay)
		}
		if n == 1 {
			if !report.Blocked {
				t.Fatal(report)
			}
			write(t, b, wire(2))
			write(t, a, wire(1))
		}
		if !report.Blocked {
			committed++
			if committed == first.Position+1 {
				if err := w.Retry(second.PeerCode, index); err != urex.ErrInvalidParam {
					t.Fatal("retry on wrong peer", err)
				}
				if err := w.Retry(peer, first.Exchange); err != urex.ErrInvalidParam {
					t.Fatal("used exchange number as output index", err)
				}
				for {
					err := w.Retry(peer, index)
					if err != iox.ErrWouldBlock {
						if err != nil {
							t.Fatal(err)
						}
						break
					}
					poll()
				}
				if err := w.Retry(peer, index); err != urex.ErrInvalidParam {
					t.Fatal("duplicate retry", err)
				}
			}
		}
		if report.Done {
			if report.Value != 1 || committed != 7 {
				t.Fatal(report, committed)
			}
			break
		}
		poll()
	}
	for s.Settle() == iox.ErrWouldBlock {
		poll()
	}
	if err := s.Settle(); err != nil {
		t.Fatal(err)
	}
	receive(t, a, wire(1))
	receive(t, a, wire(1))
	receive(t, b, wire(1))
}
