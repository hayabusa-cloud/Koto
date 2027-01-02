// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package wire_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"sync/atomic"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/lobby/wire"
)

func TestBufferedVoteReturnsBeforePeerEntry(t *testing.T) {
	var bytesOnWire bytes.Buffer
	sender := wire.NewStreams([]wire.StreamPeer{{Name: "rx", Conn: &bytesOnWire}})
	receiver := wire.NewStreams([]wire.StreamPeer{{Name: "tx", Conn: &bytesOnWire}})
	var clock atomic.Uint64
	var tx, rx wire.CallLog
	sender.RecordCalls(&tx, &clock)
	receiver.RecordCalls(&rx, &clock)
	if _, err := sender.SendBool(true); err != nil {
		t.Fatal(err)
	}
	if vote, _, err := receiver.ReceiveBool(); err != nil || !vote {
		t.Fatalf("received %v, %v", vote, err)
	}
	if len(tx.Polls) != 1 || len(rx.Polls) != 1 || tx.Polls[0].Leave >= rx.Polls[0].Enter {
		t.Fatalf("expected disjoint observed calls: %v, %v", tx, rx)
	}
}

func TestReceiptAndBallotLifetime(t *testing.T) {
	for _, receipt := range []byte{0, 0xa5} {
		var written bytes.Buffer
		stream := struct {
			io.Reader
			io.Writer
		}{bytes.NewReader([]byte{receipt}), &written}
		p := wire.NewStreams([]wire.StreamPeer{{Name: "table", Conn: stream, Receipt: true}})
		if _, err := p.ReleaseBallot(); err == nil {
			t.Fatal("released a ballot in an open session")
		}
		n, err := p.SendBool(true)
		if n != 1 || !bytes.Equal(written.Bytes(), []byte{1}) {
			t.Fatalf("physical send: %d bytes, %x", n, written.Bytes())
		}
		if receipt != 0xa5 {
			if err == nil || len(p.Frames) != 0 {
				t.Fatalf("committed without receipt: %v, %v", p.Frames, err)
			}
			if _, err := p.Close(); err == nil {
				t.Fatal("closed with outstanding delivery")
			}
			continue
		}
		if err != nil || len(p.Frames) != 1 || p.Frames[0] != (wire.Frame{Peer: "table", Sent: true, Value: true}) {
			t.Fatalf("delivery: %v, %v", p.Frames, err)
		}
		if _, err := p.Close(); err != nil || p.Finished() {
			t.Fatalf("close with a live ballot: %v", err)
		}
		if _, err := p.ReleaseBallot(); err != nil || !p.Finished() {
			t.Fatalf("release after close: %v", err)
		}
		if _, err := p.ReleaseBallot(); err == nil {
			t.Fatal("released the ballot twice")
		}
	}
}

type byteCall struct {
	write bool
	octet byte
	n     int
	err   error
}

type stream struct {
	t     *testing.T
	calls []byteCall
}

func (s *stream) transfer(b []byte, write bool) (int, error) {
	s.t.Helper()
	if len(s.calls) == 0 {
		s.t.Fatal("repeated a completed stream operation")
	}
	c := s.calls[0]
	s.calls = s.calls[1:]
	if c.write != write || len(b) != 1 {
		s.t.Fatalf("unexpected transfer: write=%t, buffer length=%d, want %+v", write, len(b), c)
	}
	if write {
		if b[0] != c.octet {
			s.t.Fatalf("wrote %x, want %x", b[0], c.octet)
		}
	} else {
		// io.Reader may use the slice as scratch even when it returns zero.
		b[0] = c.octet
	}
	return c.n, c.err
}

func (s *stream) Read(b []byte) (int, error)  { return s.transfer(b, false) }
func (s *stream) Write(b []byte) (int, error) { return s.transfer(b, true) }

func TestOneShotRejectsLiveTail(t *testing.T) {
	for _, send := range []bool{false, true} {
		for _, control := range []error{iox.ErrMore, errors.Join(iox.ErrMore, iox.ErrWouldBlock)} {
			s := &stream{t, []byteCall{{send, 1, 1, control}}}
			p := wire.NewStreams([]wire.StreamPeer{{Name: "peer", Conn: s, OneShot: true}})
			for _, want := range []uint64{1, 0} {
				var n uint64
				var err error
				if send {
					n, err = p.SendBool(true)
				} else {
					_, n, err = p.ReceiveBool()
				}
				if n != want || err != wire.ErrLiveTail || p.Committed() != 0 {
					t.Fatalf("send=%t: progress=%d control=%v commits=%d", send, n, err, p.Committed())
				}
			}
		}
	}
}

func TestEveryBallotCut(t *testing.T) {
	signals := []error{nil, iox.ErrWouldBlock, iox.ErrMore, errors.Join(iox.ErrMore, iox.ErrWouldBlock)}
	for _, send := range []bool{false, true} {
		for _, bit := range []byte{0, 1} {
			for _, receipt := range []bool{false, true} {
				for i, dataSignal := range signals {
					for j, ackSignal := range signals {
						if !receipt && j != 0 {
							continue
						}
						name := fmt.Sprintf("send=%t/value=%d/receipt=%t/data=%d/ack=%d", send, bit, receipt, i, j)
						t.Run(name, func(t *testing.T) {
							checkBallot(t, send, bit, receipt, dataSignal, ackSignal)
						})
					}
				}
			}
		}
	}
}

func checkBallot(t *testing.T, send bool, bit byte, receipt bool, dataSignal, ackSignal error) {
	t.Helper()
	s := &stream{t, []byteCall{
		{send, bit, 0, iox.ErrWouldBlock},
		{send, bit, 0, iox.ErrMore},
		{send, bit, 1, dataSignal},
	}}
	if receipt {
		s.calls = append(s.calls, byteCall{!send, 0xa5, 0, iox.ErrWouldBlock}, byteCall{!send, 0xa5, 1, ackSignal})
	}
	p := wire.NewStreams([]wire.StreamPeer{{Name: "peer", Conn: s, Receipt: receipt}})
	value := bit == 1
	poll := func(want uint64, wantErr error) {
		t.Helper()
		var got bool
		var n uint64
		var err error
		if send {
			n, err = p.SendBool(value)
		} else {
			got, n, err = p.ReceiveBool()
		}
		if n != want || err != wantErr || (!send && got != (wantErr == nil && value)) {
			t.Fatalf("got (%t,%d,%v), expected progress %d and control %v", got, n, err, want, wantErr)
		}
		if err == nil {
			return
		}
		if p.Committed() != 0 || len(p.Frames) != 0 {
			t.Fatal("published the ballot on a pending poll")
		}
		// Even a zero-byte poll can leave the original operation suspended.
		if n, err := p.SendBool(!value); n != 0 || !iox.IsFailure(err) {
			t.Fatalf("replaced the pending ballot: %d, %v", n, err)
		}
		if send {
			if _, n, err := p.ReceiveBool(); n != 0 || !iox.IsFailure(err) {
				t.Fatalf("changed a pending send to a receive: %d, %v", n, err)
			}
		}
	}
	poll(0, iox.ErrWouldBlock)
	poll(0, iox.ErrMore)
	progress := uint64(1)
	if dataSignal != nil {
		poll(progress, dataSignal)
		progress = 0
	}
	if receipt {
		poll(progress, iox.ErrWouldBlock)
		progress = 0
		if ackSignal != nil {
			poll(0, ackSignal)
		}
	}
	poll(progress, nil)
	want := wire.Frame{Peer: "peer", Sent: send, Value: value}
	if len(s.calls) != 0 || p.Committed() != 1 || len(p.Frames) != 1 || p.Frames[0] != want {
		t.Fatalf("remaining transfers %v, commitments %d, frames %v", s.calls, p.Committed(), p.Frames)
	}
}

func TestShortReadAndTerminalErrors(t *testing.T) {
	s := &stream{t, []byteCall{{false, 0xff, 0, nil}, {false, 1, 1, io.EOF}}}
	p := wire.NewStreams([]wire.StreamPeer{{Conn: s}})
	if _, n, err := p.ReceiveBool(); n != 0 || err != iox.ErrWouldBlock {
		t.Fatalf("empty read: %d, %v", n, err)
	}
	if v, n, err := p.ReceiveBool(); !v || n != 1 || err != nil {
		t.Fatalf("complete final byte: %t, %d, %v", v, n, err)
	}
	for _, tc := range []struct {
		name    string
		send    bool
		calls   []byteCall
		wantN   uint64
		wantErr error
	}{
		{"bad ballot", false, []byteCall{{false, 2, 1, iox.ErrMore}}, 1, nil},
		{"bad receipt", true, []byteCall{{true, 1, 1, nil}, {false, 1, 1, iox.ErrWouldBlock}}, 1, nil},
		{"short receipt write", false, []byteCall{{false, 1, 1, nil}, {true, 0xa5, 0, nil}}, 1, io.ErrShortWrite},
		{"failed write with progress", true, []byteCall{{true, 1, 1, io.ErrClosedPipe}}, 1, io.ErrClosedPipe},
		{"empty stream", false, []byteCall{{false, 0, 0, io.EOF}}, 0, io.EOF},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := &stream{t, tc.calls}
			p := wire.NewStreams([]wire.StreamPeer{{Conn: s, Receipt: true}})
			var n uint64
			var err error
			if tc.send {
				n, err = p.SendBool(true)
			} else {
				_, n, err = p.ReceiveBool()
			}
			if !iox.IsFailure(err) || n != tc.wantN || tc.wantErr != nil && err != tc.wantErr {
				t.Fatalf("first poll: %d, %v", n, err)
			}
			if _, n, again := p.ReceiveBool(); again != err || n != 0 || p.Committed() != 0 || len(s.calls) != 0 {
				t.Fatalf("after failure: %d, %v, remaining %+v", n, again, s.calls)
			}
		})
	}
}
