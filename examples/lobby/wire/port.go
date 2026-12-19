// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package wire binds Koto session actions to one-byte synchronous streams.
package wire

import (
	"fmt"
	"io"
	"net"

	"code.hybscloud.com/cove"
	"code.hybscloud.com/iox"
	"code.hybscloud.com/tempo"
)

type event uint8

const (
	message event = iota
	closeSession
	releaseBallot
)

// The session counts remaining commitments. The ballot buffer has a
// separate lifetime, observable even after the endpoint has closed.
type frontier struct {
	remaining int
	closed    bool
}

func (f frontier) Step(e event) frontier {
	switch e {
	case message:
		f.remaining--
	case closeSession:
		f.closed = true
	}
	return f
}
func (f frontier) Observe() frontier { return f }

type ballot bool

func (b ballot) Step(e event) ballot {
	if e == releaseBallot {
		return false
	}
	return b
}
func (b ballot) Observe() bool { return bool(b) }

type observation = tempo.Pair[frontier, bool]

func ownsBallot(s observation) bool { return s.Right }

var (
	mayExchange = cove.All[observation](ownsBallot, func(s observation) bool {
		return !s.Left.closed && s.Left.remaining > 0
	})
	mayRelease = cove.All[observation](ownsBallot, func(s observation) bool { return s.Left.closed })
)

type Peer struct {
	Name    string
	Conn    net.Conn
	Receipt bool
}

// StreamPeer can use any duplex byte stream, including a bounded session endpoint.
// Both peers must agree whether each ballot needs a receipt.
type StreamPeer struct {
	Name    string
	Conn    io.ReadWriter
	Receipt bool
}

type Frame struct {
	Peer  string
	Sent  bool
	Value bool
}

type exchangePhase uint8

const (
	idle exchangePhase = iota
	needPayload
	needReceipt
	readyToCommit
)

// Port has one poller. A handoff transfers the port with its compiled role.
// After an iox control signal, repeat the same call on the same port, even
// if the previous poll transferred zero bytes.
type Port struct {
	log     *CallLog
	route   []Peer
	streams []StreamPeer
	history tempo.Product[frontier, ballot, event, frontier, bool]
	buffer  *[2]byte // The retained ballot and a separate receipt octet.
	phase   exchangePhase
	sending bool
	failure error
	Frames  []Frame
}

func New(route []Peer) *Port {
	p := newPort(len(route))
	p.route = route
	return p
}

func NewStreams(route []StreamPeer) *Port {
	p := newPort(len(route))
	p.streams = route
	return p
}

func newPort(slots int) *Port {
	return &Port{history: tempo.Both(frontier{remaining: slots}, ballot(true)), buffer: new([2]byte)}
}

func (p *Port) next() (StreamPeer, error) {
	state := p.history.Observe()
	if !cove.Need(state, mayExchange) {
		return StreamPeer{}, fmt.Errorf("wire action outside open session")
	}
	if p.streams != nil {
		return p.streams[len(p.streams)-state.Left.remaining], nil
	}
	peer := p.route[len(p.route)-state.Left.remaining]
	return StreamPeer{peer.Name, peer.Conn, peer.Receipt}, nil
}

// SendBool reports the payload bytes written in this poll.
func (p *Port) SendBool(v bool) (uint64, error) {
	_, n, err := p.exchange(true, v)
	return n, err
}

// ReceiveBool reports the payload bytes read in this poll. The Boolean is
// available when the exchange commits, including any receipt it requires.
func (p *Port) ReceiveBool() (bool, uint64, error) {
	return p.exchange(false, false)
}

// A poll reports only the payload bytes it moved. A control can accompany a
// completed byte. Save that progress before returning to the same instruction.
func (p *Port) exchange(send, value bool) (received bool, progress uint64, err error) {
	if p.failure != nil {
		return false, 0, p.failure
	}
	peer, err := p.next()
	if err != nil {
		return false, 0, err
	}
	if log := p.log; log != nil {
		enter := log.clock.Add(1)
		defer func() {
			if send {
				log.finish(enter, []any{"send", peer.Name, value}, nil, err)
			} else {
				log.finish(enter, []any{"recv", peer.Name, "Bool"}, received, err)
			}
		}()
	}
	if p.phase == idle {
		// A full session queue can retain the send before any byte moves.
		p.sending = send
		p.phase = needPayload
		if send {
			p.buffer[0] = 0
			if value {
				p.buffer[0] = 1
			}
		}
	} else if p.sending != send || send && value != (p.buffer[0] == 1) {
		return false, 0, fmt.Errorf("retry the pending ballot with its original direction and value")
	}
	if p.phase == needPayload {
		n, err := transferByte(peer.Conn, p.buffer[:1:1], send)
		if n == 1 {
			progress = 1
			if p.buffer[0] > 1 {
				err = fmt.Errorf("invalid ballot byte %d", p.buffer[0])
			}
			p.phase = readyToCommit
			if peer.Receipt {
				p.phase = needReceipt
			}
		}
		if err != nil {
			return false, progress, p.report(err)
		}
	}
	if p.phase == needReceipt {
		if !send {
			p.buffer[1] = 0xa5
		}
		n, err := transferByte(peer.Conn, p.buffer[1:], !send)
		if n == 1 {
			p.phase = readyToCommit
			if p.buffer[1] != 0xa5 {
				err = fmt.Errorf("invalid delivery receipt %x", p.buffer[1])
			}
		}
		if err != nil {
			return false, progress, p.report(err)
		}
	}
	v := p.buffer[0] == 1
	p.phase = idle
	p.history = p.history.Step(message)
	p.Frames = append(p.Frames, Frame{Peer: peer.Name, Sent: send, Value: v})
	return v, progress, nil
}

func (p *Port) report(err error) error {
	if iox.IsFailure(err) {
		p.failure = err
	}
	return err
}

func transferByte(conn io.ReadWriter, b []byte, write bool) (int, error) {
	if write {
		n, err := conn.Write(b)
		if n != 1 && err == nil {
			return 0, io.ErrShortWrite
		}
		return n, err
	}
	n, err := conn.Read(b)
	switch {
	case n == 1 && !iox.IsSemantic(err):
		// Match io.ReadFull for an ordinary read that filled the byte.
		return 1, nil
	case n == 0 && err == nil:
		return 0, iox.ErrWouldBlock
	default:
		return n, err
	}
}

func (p *Port) Close() (uint64, error) {
	s := p.history.Observe().Left
	if s.closed || s.remaining != 0 {
		return 0, fmt.Errorf("cannot close with %d outstanding messages or an already closed session", s.remaining)
	}
	if log := p.log; log != nil {
		enter := log.clock.Add(1)
		defer log.finish(enter, []any{"close"}, nil, nil)
	}
	p.history = p.history.Step(closeSession)
	return 0, nil
}

func (p *Port) ReleaseBallot() (uint64, error) {
	s := p.history.Observe()
	if !cove.Need(s, mayRelease) {
		return 0, fmt.Errorf("ballot release requires session close and live ownership")
	}
	if log := p.log; log != nil {
		enter := log.clock.Add(1)
		defer log.finish(enter, []any{"release", "buffer", 0}, nil, nil)
	}
	p.buffer = nil
	p.history = p.history.Step(releaseBallot)
	return 0, nil
}
func (p *Port) Finished() bool {
	s := p.history.Observe()
	return s.Left.closed && !s.Right
}

// Committed counts successful messages, session close, and ballot release.
func (p *Port) Committed() int {
	s := p.history.Observe()
	count := len(p.route) + len(p.streams) - s.Left.remaining
	if s.Left.closed {
		count++
	}
	if !s.Right {
		count++
	}
	return count
}
