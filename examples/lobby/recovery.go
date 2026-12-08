// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"fmt"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/lobby/custody"
)

// The lost acknowledgment belongs to a completed instruction. Room streams
// wait for readiness inside Read/Write, including the receipt-cut experiment.
func settledStep(p participant) (bool, bool, error) {
	for {
		_, value, finished, err := p.machine.Step(p.port)
		if !iox.IsSemantic(err) {
			return value, finished, err
		}
	}
}

// The table and its wire port stay with the custodian. The first worker
// disappears after its receive, before retaining the acknowledgment.
func playWithLostReply(p participant, done chan<- result) {
	var gate custody.Gate
	var firstErr error
	_, outcome, err := gate.Poll(0, func() bool {
		_, finished, e := settledStep(p)
		firstErr = e
		if e == nil && finished {
			firstErr = fmt.Errorf("table returned on its first poll")
		}
		return true
	})
	if err != nil || outcome != custody.Applied || firstErr != nil {
		done <- result{name: p.name, err: fmt.Errorf("initial table poll: %v %v %v", err, outcome, firstErr)}
		return
	}
	go func() {
		var firstFrames int
		ticket, err := gate.Take(func() { firstFrames = len(p.port.Frames) })
		if err != nil || firstFrames != 1 {
			done <- result{name: p.name, err: fmt.Errorf("table recovery after %d frames: %v", firstFrames, err)}
			return
		}
		retried := false
		_, late, err := gate.Poll(0, func() bool { retried = true; return false })
		if err != nil || late != custody.Stale || retried {
			done <- result{name: p.name, err: fmt.Errorf("lost receive acknowledgment: %v %v", late, err)}
			return
		}
		for {
			var value, finished bool
			var stepErr error
			next, applied, err := gate.Poll(ticket, func() bool {
				value, finished, stepErr = settledStep(p)
				return true
			})
			if err != nil || applied != custody.Applied || stepErr != nil {
				done <- result{name: p.name, err: fmt.Errorf("resumed table poll: %v %v %v", err, applied, stepErr)}
				return
			}
			if finished {
				if !p.port.Finished() {
					done <- result{name: p.name, err: fmt.Errorf("outstanding session or ballot after recovery")}
					return
				}
				done <- result{name: p.name, value: value, frames: p.port.Frames, moved: true}
				return
			}
			ticket = next
		}
	}()
}
