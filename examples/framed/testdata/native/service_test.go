// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"net"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/framed/award"
	"code.hybscloud.com/urex"
)

// Exercise only the exported API. Change workers after each poll, including
// a blocked receive, an accepted send, and the terminal release.
func TestService(t *testing.T) {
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
		if _, ok := old.Drive(n); ok || old.Retry(2, 0) != urex.ErrClosed {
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
			if committed == 4 {
				if err := w.Retry(3, 0); err != urex.ErrInvalidParam {
					t.Fatal("retry on wrong peer", err)
				}
				for {
					err := w.Retry(2, 0)
					if err != iox.ErrWouldBlock {
						if err != nil {
							t.Fatal(err)
						}
						break
					}
					poll()
				}
				if err := w.Retry(2, 0); err != urex.ErrInvalidParam {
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
