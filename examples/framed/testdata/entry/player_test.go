// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package player

import (
	"bufio"
	"context"
	"errors"
	"fmt"
	"net"
	"os"
	"os/exec"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/custody"
	"code.hybscloud.com/urex"
)

const badge = 0x12345678

func inputs(t *testing.T) Inputs {
	t.Helper()
	var slots [2]custody.Slot[uint32]
	var in Inputs
	for i, word := range [2]uint32{badge, 42} {
		c, ok := slots[i].Acquire(0, word)
		if !ok {
			t.Fatal("acquire")
		}
		if in[i], ok = c.Delegate(Recipient); !ok {
			t.Fatal("delegate")
		}
	}
	return in
}

func TestEntry(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()
	in := inputs(t)
	if _, _, err := Open(ctx, nil, nil, in); err == nil || !custody.CanTakeAll(Recipient, in[:]) {
		t.Fatal("failed setup lost a transfer", err)
	}
	court := exec.CommandContext(ctx, "../court", "player", "listen://127.0.0.1:0")
	court.Stderr = os.Stderr
	out, err := court.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := court.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if court.ProcessState == nil {
			cancel()
			court.Wait()
		}
	}()
	reader := bufio.NewReader(out)
	var addr string
	if _, err := fmt.Fscanln(reader, &addr); err != nil {
		t.Fatal(err)
	}
	s, w, err := Open(ctx, map[string]string{"court": addr}, nil, in)
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := s.Shutdown(); err != nil {
			t.Error(err)
		}
	}()
	if s.h.frames[0].word != badge || s.h.frames[1].word != 42 {
		t.Fatal("initial words", s.h.frames)
	}
	for _, ticket := range in {
		if _, ok := ticket.Accept(Recipient); ok {
			t.Fatal("transfer replayed after installation")
		}
	}
	pump := func() {
		t.Helper()
		if err := ctx.Err(); err != nil {
			t.Fatal(err)
		}
		if err := s.Poll(); err != nil && err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
	}
	for n := uint64(1); ; n++ {
		pc := s.h.cursor.position
		r, ok := w.Drive(n)
		if !ok || r.Failed {
			t.Fatal(r, s.h.fault)
		}
		if n == 2 {
			// No intervening Poll. The original receipt still owns the send.
			if pc != 1 || !r.Blocked || s.h.frames[1].loan == nil || s.h.frames[0].word != badge {
				t.Fatal("premature release", r)
			}
			old := w
			if w, err = s.Replace(old); err != nil {
				t.Fatal(err)
			}
			if _, ok := old.Drive(n); ok {
				t.Fatal("stale worker")
			}
			if saved, ok := w.Drive(n); !ok || saved != r {
				t.Fatal("lost report", saved)
			}
		}
		if r.Blocked {
			pump()
			continue
		}
		if pc == 5 && (s.h.frames[0].word != badge || s.h.frames[1].word != 1) {
			t.Fatal("returned badge or reused vote cell", s.h.frames)
		}
		if r.Done {
			if r.Value != 1 || s.h.frames != [2]buffer{} {
				t.Fatal(r, s.h.frames)
			}
			break
		}
	}
	for err = s.Settle(); err == iox.ErrWouldBlock; err = s.Settle() {
		pump()
	}
	if err != nil {
		t.Fatal(err)
	}
	var result int
	if _, err := fmt.Fscanln(reader, &result); err != nil || result != 1 {
		t.Fatal(result, err)
	}
	if err := court.Wait(); err != nil {
		t.Fatal(err)
	}
}

func TestRecheckAfterAnnounce(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	in := inputs(t)
	announce := func(addr string) error {
		c, ok := in[1].Accept(Recipient)
		if !ok {
			return errors.New("transfer consumed before setup")
		}
		if _, ok := c.Release(); !ok {
			return errors.New("release")
		}
		conn, err := (&net.Dialer{}).DialContext(ctx, "tcp4", addr)
		if err == nil {
			t.Cleanup(func() { conn.Close() })
		}
		return err
	}
	s, w, err := Open(ctx, map[string]string{"court": "listen://127.0.0.1:0"}, announce, in)
	if !errors.Is(err, urex.ErrInvalidParam) || s.h != nil || w.w != nil || !custody.CanTakeAll(Recipient, in[:1]) {
		t.Fatal("partial import", err)
	}
}
