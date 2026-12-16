// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"encoding/json"
	"io"
	"os"
	"testing"

	"code.hybscloud.com/tempo"
)

// One scoreboard cut per connection. The host assigns bits 0, 1 and 2
// to the three generation-one requests. Both peers install the same order.
type key struct{ Token, Generation uint64 }

type column struct {
	key
	Rank           int
	Before, Packet [6]byte
}

type archive struct {
	Kept, Tag byte
	Symbols   [3]byte
}

type book struct {
	Feasible bool
	Needed   []key
	Full     [6]byte
	Columns  [3]column
	Save     []struct {
		Kept, Tag byte
		Values    [1]byte
	}
	Send []archive
}

func (b *book) first(mask byte) int {
	best := -1
	for i, c := range b.Columns {
		if mask&(1<<(c.Token-1)) != 0 && (best < 0 || c.Rank < b.Columns[best].Rank) {
			best = i
		}
	}
	return best
}

func (b *book) label(done byte, i int) byte {
	if q := b.first(7 &^ done); q >= 0 {
		return b.Columns[q].Before[i]
	}
	return b.Full[i]
}

func (b *book) save(t *testing.T, kept, turn byte) byte {
	t.Helper()
	for _, r := range b.Save {
		if r.Kept == kept && r.Values[0] == turn {
			return r.Tag
		}
	}
	t.Fatal("missing save row")
	return 0
}

func (b *book) emit(t *testing.T, kept, tag, batch byte) byte {
	t.Helper()
	for _, r := range b.Send {
		if r.Kept == kept && r.Tag == tag {
			return batch | r.Symbols[b.first(batch)]<<3
		}
	}
	t.Fatal("missing send row")
	return 0
}

// The book is immutable. Copies of the residual contain no transport,
// frame or authority. An impossible transition rejects the report.
type observation struct {
	done, label byte
	rejected    bool
}

type prediction struct {
	table *book
	observation
}

func (p prediction) Observe() observation { return p.observation }

func (p prediction) Step(packet byte) prediction {
	batch, symbol := packet&7, packet>>3
	if !p.rejected && batch != 0 && p.table != nil {
		column := p.table.Columns[p.table.first(batch)]
		for i, value := range column.Packet {
			if value == symbol && p.table.label(p.done, i) == p.label {
				p.done |= batch
				p.label = p.table.label(p.done, i)
				return p
			}
		}
	}
	p.rejected = true
	return p
}

// The transport supplies the next intact byte. Only this function reads.
func receive[R tempo.Residual[R, byte, observation]](t *testing.T, src io.Reader, state R) R {
	t.Helper()
	var wire [1]byte
	if _, err := io.ReadFull(src, wire[:]); err != nil {
		t.Fatal(err)
	}
	return state.Step(wire[0])
}

func sendBytes(tx io.Writer, wire []byte) <-chan error {
	wrote := make(chan error, 1)
	go func() {
		n, err := tx.Write(wire)
		if err == nil && n != len(wire) {
			err = io.ErrShortWrite
		}
		wrote <- err
	}()
	return wrote
}

// Only the first board grant was acknowledged. The other may still be
// in flight on the old path. The clock grant never reached the worker.
func changePath(t *testing.T, b *book) {
	old, first, err := streams(t.Context(), "tcp")
	if err != nil {
		t.Fatal(err)
	}
	defer old.Close()
	defer first.Close()
	next, second, err := streams(t.Context(), "sess")
	if err != nil {
		t.Fatal(err)
	}
	defer next.Close()
	defer second.Close()
	const issued, ack byte = 7, 1
	var needed byte
	for _, q := range b.Needed {
		needed |= 1 << (q.Token - 1)
	}
	batch := issued & needed &^ ack
	if batch != 6 {
		t.Fatalf("wrong repair batch %03b", batch)
	}
	for turn := range byte(6) {
		lane := (turn/2 + turn%2) % 3
		tag := b.save(t, lane, turn)
		for _, delayed := range []bool{false, true} {
			before := sendBytes(old, []byte{b.emit(t, lane, tag, 1), b.emit(t, lane, tag, 2)})
			state := receive(t, first, prediction{table: b})
			if !delayed {
				state = receive(t, first, state)
			}
			after := sendBytes(next, []byte{b.emit(t, lane, tag, batch)})
			state = receive(t, second, state)
			if got := state.Observe(); got != (observation{issued, turn, false}) {
				t.Fatalf("turn %d, delayed %v, got %+v after repair", turn, delayed, got)
			}
			if delayed && receive(t, first, state) != state {
				t.Fatal("late delivery changed the repaired prediction")
			}
			if err := <-before; err != nil {
				t.Fatal(err)
			}
			if err := <-after; err != nil {
				t.Fatal(err)
			}
		}
	}
}

func TestScoreUpdates(t *testing.T) {
	raw, err := os.ReadFile("score.json")
	if err != nil {
		t.Fatal(err)
	}
	var trace struct{ Updates book }
	if err := json.Unmarshal(raw, &trace); err != nil {
		t.Fatal(err)
	}
	b := &trace.Updates
	if !b.Feasible || len(b.Needed) != 3 {
		t.Fatal("expected all three permissions to matter")
	}
	for _, q := range b.Columns {
		if q.Token < 1 || q.Token > 3 || q.Generation != 1 {
			t.Fatal(q)
		}
	}
	initial := prediction{table: b}
	if !initial.Step(0xff).Observe().rejected {
		t.Fatal("accepted an impossible symbol")
	}
	t.Run("tcp-to-sess", func(t *testing.T) { changePath(t, b) })
	for _, transport := range []string{"pipe", "sess", "tcp"} {
		t.Run(transport, func(t *testing.T) {
			tx, rx, err := streams(t.Context(), transport)
			if err != nil {
				t.Fatal(err)
			}
			defer tx.Close()
			defer rx.Close()
			for turn := range byte(6) {
				lane := (turn/2 + turn%2) % 3
				tag := b.save(t, lane, turn)
				for _, order := range [][3]byte{{3, 3, 4}, {4, 1, 2}, {6, 3, 5}} {
					var wire [3]byte
					for i, batch := range order {
						wire[i] = b.emit(t, lane, tag, batch)
					}
					wrote := sendBytes(tx, wire[:])
					state := initial
					var done byte
					for _, batch := range order {
						state = receive(t, rx, state)
						done |= batch
						var want byte
						switch {
						case done == 7:
							want = turn
						case done&3 == 3:
							want = turn / 2
						}
						if got := state.Observe(); got != (observation{done, want, false}) {
							t.Fatalf("turn %d, order %v, got %+v, want %d at %d", turn, order, got, want, done)
						}
					}
					if err := <-wrote; err != nil {
						t.Fatal(err)
					}
				}
			}
		})
	}
}
