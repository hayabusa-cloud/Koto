// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed

import "code.hybscloud.com/iox"

// The two bids arrive on ordered streams. Keep the first committed reply
// by value. Retrying it needs neither the source slot nor another Step.
type Round struct {
	FirstFrame Payload
	Bids       [2]uint32
	Next       int
	Winner     uint32
	Other      uint32
	Post       func([]byte) error
}

func (r *Round) Read() (uint32, uint64, error) {
	v := r.Bids[r.Next]
	r.Next++
	return v, 1, nil
}

func (r *Round) Acquire() (uint64, error) { return r.FirstFrame.Acquire() }

func (r *Round) First(v uint32) (uint64, error) {
	n, err := r.FirstFrame.Publish(v)
	if err == nil {
		r.Winner = v
	}
	return n, err
}

func (r *Round) Second(v uint32) (uint64, error) {
	if r.Post == nil {
		return 0, iox.ErrWouldBlock
	}
	if err := r.Post([]byte{3, byte(v)}); err != nil {
		return 0, err
	}
	r.Other = v
	return 1, nil
}

func (r *Round) End() (uint64, error)     { return r.FirstFrame.CloseOutput() }
func (r *Round) Release() (uint64, error) { return r.FirstFrame.ReleasePayload() }
