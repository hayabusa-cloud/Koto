// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody

// Report is one numbered poll, including partial progress on a refusal.
// The host must keep any returned error stable while the report is current.
type Report struct {
	Number, Progress uint64
	Value            uint32
	Done             bool
	Err              error
}

type window struct {
	last      Report
	terminal  bool
	retryable func(error) bool
}

// Driver grants access to the owner's most recent poll. As for Worker,
// the owner serializes every operation. Only request numbers and replies
// need cross a worker connection.
type Driver[M, H any, P Machine[M, H]] struct {
	worker Worker[M, H, P]
	saved  *window
}

// Numbered consumes w and all its copies. The replacement starts at
// request 1 at the current machine position. A non-nil error is terminal
// unless retryable classifies it as temporary. A nil classifier treats
// every error as terminal.
func (w Worker[M, H, P]) Numbered(retryable func(error) bool) (Driver[M, H, P], bool) {
	if !w.current() {
		return Driver[M, H, P]{}, false
	}
	next, ok := w.Move(w.run.host)
	if !ok {
		return Driver[M, H, P]{}, false
	}
	return Driver[M, H, P]{next, &window{retryable: retryable}}, true
}

// Move transfers the grant while retaining both the host and the reply.
func (d Driver[M, H, P]) Move(owner *H) (Driver[M, H, P], bool) {
	next, ok := d.worker.Move(owner)
	if !ok {
		return Driver[M, H, P]{}, false
	}
	return Driver[M, H, P]{next, d.saved}, true
}

// Drive repeats the last reply or issues the next poll. A blocked attempt
// consumes its number. The caller must acknowledge the reply before asking
// for a new number. A false result leaves the machine and reply unchanged.
func (d Driver[M, H, P]) Drive(number uint64) (Report, bool) {
	if number == 0 || !d.worker.current() {
		return Report{}, false
	}
	s := d.saved
	if number == s.last.Number {
		return s.last, true
	}
	if s.terminal || number-1 != s.last.Number {
		return Report{}, false
	}
	r := d.worker.run
	r.busy = true
	n, v, done, err := P(&r.machine).Step(r.host)
	s.terminal = done || err != nil && (s.retryable == nil || !s.retryable(err))
	s.last = Report{number, n, v, done, err}
	r.busy = false
	return s.last, true
}
