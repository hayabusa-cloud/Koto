// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"io"
	"sync"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/kont"
	"code.hybscloud.com/sess"
	"code.hybscloud.com/takt"
)

// Each side belongs to one role. A table hands it to its successor together
// with its machine. Close may run concurrently to interrupt either side.
type sessionStream struct {
	endpoint *sess.Endpoint
	ctx      context.Context
	cancel   context.CancelCauseFunc
	changed  *sync.Cond
}

func sessionPair(parent context.Context) (io.ReadWriteCloser, io.ReadWriteCloser, error) {
	a, b := sess.New()
	ctx, cancel := context.WithCancelCause(parent)
	changed := sync.NewCond(new(sync.Mutex))
	context.AfterFunc(ctx, func() {
		changed.L.Lock()
		changed.Broadcast()
		changed.L.Unlock()
	})
	return &sessionStream{a, ctx, cancel, changed}, &sessionStream{b, ctx, cancel, changed}, nil
}

// perform retains the same suspension while the queue is full or empty.
// Both ends hold the edge lock from the queue attempt until Wait releases it.
func (s *sessionStream) perform[O kont.Op[O, A], A any](op O) (A, error) {
	_, pending := takt.Step(kont.ExprPerform(op))
	s.changed.L.Lock()
	defer s.changed.L.Unlock()
	for s.ctx.Err() == nil {
		value, next, err := sess.Advance(s.endpoint, pending)
		if err == nil {
			s.changed.Signal()
			return value, nil
		}
		if !iox.IsWouldBlock(err) {
			next.Discard()
			return value, err
		}
		pending = next
		s.changed.Wait()
	}
	pending.Discard()
	var zero A
	return zero, context.Cause(s.ctx)
}

func (s *sessionStream) Read(b []byte) (int, error) {
	if len(b) == 0 {
		return 0, nil
	}
	v, err := s.perform(sess.Recv[byte]{})
	if err != nil {
		return 0, err
	}
	b[0] = v
	return 1, nil
}

func (s *sessionStream) Write(b []byte) (int, error) {
	for i, v := range b {
		if _, err := s.perform(sess.Send[byte]{Value: v}); err != nil {
			return i, err
		}
	}
	return len(b), nil
}

func (s *sessionStream) Close() error {
	s.cancel(io.ErrClosedPipe)
	return nil
}
