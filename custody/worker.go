// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody

import "errors"

// Machine is the pointer receiver of a generated polling machine.
type Machine[M, H any] interface {
	*M
	Step(*H) (uint64, uint32, bool, error)
}

// Worker permits polling one session through its original owner. The host
// routes calls to that owner even when the worker runs in another process.
type Worker[M, H any, P Machine[M, H]] struct {
	run        *session[M, H]
	generation uint64
}

type session[M, H any] struct {
	machine    M
	host       *H
	generation uint64
	busy       bool
}

// Start creates one zero-state machine. The caller supplies an exclusive host.
func Start[M, H any, P Machine[M, H]](host *H) Worker[M, H, P] {
	if host == nil {
		return Worker[M, H, P]{}
	}
	return Worker[M, H, P]{run: &session[M, H]{host: host}}
}

func (w Worker[M, H, P]) current() bool {
	return w.run != nil && w.run.generation == w.generation && !w.run.busy
}

// Move refuses to detach the machine. Old tickets stop working before this
// call returns. The current ticket remains valid on refusal.
func (w Worker[M, H, P]) Move(owner *H) (Worker[M, H, P], bool) {
	if !w.current() || owner != w.run.host || w.generation == ^uint64(0) {
		return Worker[M, H, P]{}, false
	}
	w.run.generation++
	w.generation++
	return w, true
}

var ErrWorker = errors.New("inactive protocol worker")

func (w Worker[M, H, P]) Step() (uint64, uint32, bool, error) {
	if !w.current() {
		return 0, 0, false, ErrWorker
	}
	w.run.busy = true
	n, v, done, err := P(&w.run.machine).Step(w.run.host)
	w.run.busy = false
	return n, v, done, err
}
