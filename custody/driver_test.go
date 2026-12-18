// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody_test

import (
	"errors"
	"testing"

	"code.hybscloud.com/koto/custody"
)

type counter struct{ polls int }
type countdown struct{ remaining int }

var wait = errors.New("partial")

func (m *countdown) Step(c *counter) (uint64, uint32, bool, error) {
	c.polls++
	switch c.polls {
	case 1:
		m.remaining = 2
		return 3, 0, false, wait
	default:
		m.remaining--
		return 1, uint32(m.remaining), m.remaining == 0, nil
	}
}

func TestNumbered(t *testing.T) {
	var h counter
	w := custody.Start[countdown](&h)
	d, ok := w.Numbered(func(err error) bool { return err == wait })
	if !ok {
		t.Fatal("initial grant")
	}
	if _, _, _, err := w.Step(); err != custody.ErrWorker {
		t.Fatal("old grant", err)
	}
	if _, ok := w.Numbered(nil); ok {
		t.Fatal("old grant entered numbered mode")
	}
	for n, want := range []custody.Report{
		{Number: 1, Progress: 3, Err: wait},
		{Number: 2, Progress: 1, Value: 1},
		{Number: 3, Progress: 1, Done: true},
	} {
		if _, ok := d.Drive(want.Number + 1); ok {
			t.Fatal("gap")
		}
		got, ok := d.Drive(want.Number)
		if !ok || got != want {
			t.Fatal(got, want)
		}
		if _, ok := d.Move(&counter{}); ok {
			t.Fatal("changed owner")
		}
		old := d
		d, ok = d.Move(&h)
		if !ok {
			t.Fatal("move")
		}
		if _, ok := old.Drive(want.Number); ok {
			t.Fatal("stale grant")
		}
		if _, ok := d.Drive(want.Number - 1); ok {
			t.Fatal("expired")
		}
		if replay, ok := d.Drive(want.Number); !ok || replay != want || h.polls != n+1 {
			t.Fatal("lost reply", replay, h)
		}
	}
	if _, ok := d.Drive(4); ok || h.polls != 3 {
		t.Fatal("continued after terminal reply")
	}
}

func TestTerminalError(t *testing.T) {
	var h counter
	d, _ := custody.Start[countdown](&h).Numbered(nil)
	got, ok := d.Drive(1)
	if !ok || got.Err != wait {
		t.Fatal(got)
	}
	if _, ok := d.Drive(2); ok {
		t.Fatal("continued after failure")
	}
	if r, ok := d.Drive(1); !ok || r != got || h.polls != 1 {
		t.Fatal("failure lost")
	}
}
