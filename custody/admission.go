// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody

import (
	"errors"
	"fmt"
)

// Request identifies a physical admission in one owner's history. Both
// components are nonzero. Reusing a token requires a different generation.
type Request struct {
	Token      uint64 `json:"token"`
	Generation uint64 `json:"generation"`
}

func (q Request) Valid() bool {
	return q.Token != 0 && q.Generation != 0
}

func (q Request) String() string {
	return fmt.Sprintf("(token=%d, generation=%d)", q.Token, q.Generation)
}

var (
	ErrRequest    = errors.New("invalid request identity")
	ErrIssued     = errors.New("request already issued")
	ErrSubmitting = errors.New("submission in progress")
)

// Admissions belongs to the serialized I/O owner. Its zero value starts an
// empty history. Keep it at the same address across polls and worker moves.
// Never copy or reset it after first use. Space grows with all accepted
// requests, including those that have settled.
type Admissions struct {
	issued map[Request]struct{}
	busy   bool
}

// Issued reports whether the provider has accepted q in this history.
func (a *Admissions) Issued(q Request) bool {
	_, ok := a.issued[q]
	return ok
}

// Admit calls submit only for a fresh identity. The callback must return
// whether the provider took custody, independently of progress or error.
// An accepted request is recorded even if the callback also reports an
// error. A refused submission leaves q available for retry.
func (a *Admissions) Admit(q Request, submit func(Request) (bool, error)) (bool, error) {
	if !q.Valid() {
		return false, ErrRequest
	}
	if a.Issued(q) {
		return false, ErrIssued
	}
	if a.busy {
		return false, ErrSubmitting
	}
	a.busy = true
	accepted, err := submit(q)
	if accepted {
		if a.issued == nil {
			a.issued = make(map[Request]struct{})
		}
		a.issued[q] = struct{}{}
	}
	a.busy = false
	return accepted, err
}
