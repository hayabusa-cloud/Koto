// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package wire

import (
	"sync/atomic"

	"code.hybscloud.com/iox"
)

// CallLog belongs to one port and moves with it between workers.
type CallLog struct {
	Polls []Poll `json:"polls"`
	clock *atomic.Uint64
}

type Poll struct {
	Enter   uint64 `json:"enter"`
	Leave   uint64 `json:"leave"`
	Request []any  `json:"request"`
	Reply   []any  `json:"reply"`
}

// RecordCalls enables observation before starting the role. All ports in
// one room share the clock. Its marks express order, without measuring latency.
func (p *Port) RecordCalls(log *CallLog, clock *atomic.Uint64) {
	log.clock = clock
	log.Polls = []Poll{}
	p.log = log
}

func (l *CallLog) finish(enter uint64, request []any, value any, err error) {
	leave := l.clock.Add(1)
	var reply []any
	switch {
	case err == nil:
		reply = []any{"ok", value}
	case iox.IsWouldBlock(err):
		reply = []any{"wouldBlock"}
	case iox.IsMore(err):
		reply = []any{"errMore"}
	default:
		reply = []any{"failed"}
	}
	l.Polls = append(l.Polls, Poll{enter, leave, request, reply})
}
