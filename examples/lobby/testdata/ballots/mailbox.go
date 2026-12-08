// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"fmt"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
)

// A room worker serializes each queue. A one-slot route stores one byte.
// A five-slot route can hold one committed send behind the four in sess.
type mailbox struct {
	single           chan byte
	sender, receiver *sess.Endpoint
	extra            bool
	held, writing    *kont.Suspension[struct{}]
	reading          *kont.Suspension[byte]
}

func newMailbox(width int) mailbox {
	if width == 1 {
		return mailbox{single: make(chan byte, 1)}
	}
	sender, receiver := sess.New()
	return mailbox{sender: sender, receiver: receiver, extra: width == 5}
}

func (m *mailbox) width() int {
	if m.single != nil {
		return 1
	}
	if m.extra {
		return 5
	}
	return 4
}

func (m *mailbox) Write(p []byte) (int, error) {
	if len(p) == 0 {
		return 0, nil
	}
	if len(p) != 1 {
		return 0, fmt.Errorf("expected a one-byte ballot")
	}
	if m.single != nil {
		select {
		case m.single <- p[0]:
			return 1, nil
		default:
			return 0, iox.ErrWouldBlock
		}
	}
	if m.held != nil {
		return 0, iox.ErrWouldBlock
	}
	if m.writing == nil {
		_, m.writing = takt.Step(kont.ExprPerform(sess.Send[byte]{Value: p[0]}))
	}
	var err error
	_, m.writing, err = sess.Advance(m.sender, m.writing)
	if err == nil {
		return 1, nil
	}
	if m.extra && iox.IsWouldBlock(err) {
		m.held, m.writing = m.writing, nil
		return 1, nil
	}
	return 0, err
}

func (m *mailbox) Read(p []byte) (int, error) {
	if len(p) == 0 {
		return 0, nil
	}
	if m.single != nil {
		select {
		case p[0] = <-m.single:
			return 1, nil
		default:
			return 0, iox.ErrWouldBlock
		}
	}
	if m.reading == nil {
		_, m.reading = takt.Step(kont.ExprPerform(sess.Recv[byte]{}))
	}
	var err error
	p[0], m.reading, err = sess.Advance(m.receiver, m.reading)
	if err != nil {
		return 0, err
	}
	if m.held != nil {
		// This dequeue freed the tail slot. Append the held ballot before
		// admitting another writer, preserving FIFO order in either queue.
		_, m.held, err = sess.Advance(m.sender, m.held)
		if err != nil {
			return 1, fmt.Errorf("refill after committed dequeue: %w", err)
		}
	}
	return 1, nil
}

func (m *mailbox) retire() {
	if m.writing != nil {
		m.writing.Discard()
	}
	if m.reading != nil {
		m.reading.Discard()
	}
	if m.held != nil {
		m.held.Discard()
	}
}
