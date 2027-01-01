// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package referee

import (
	_ "embed"
	"encoding/json"
	"sync/atomic"

	"code.hybscloud.com/koto/examples/lobby/referee/revised"
)

// Role is polled by a single owner. Both generated machines contain only the
// graph address. The same Port owns all streams, session state and the ballot.
type Role struct {
	state   Original
	revised bool
}

var Switches, Restores atomic.Uint64

//go:embed resume.json
var resumeJSON []byte

//go:embed back.json
var backJSON []byte

var destinations, original []*uint32

func init() {
	if err := json.Unmarshal(resumeJSON, &destinations); err != nil {
		panic(err)
	}
	if err := json.Unmarshal(backJSON, &original); err != nil {
		panic(err)
	}
}

func (r *Role) Step(host *Host) (uint64, bool, bool, error) {
	switch committed := host.Committed(); {
	case !r.revised && committed == 1:
		if dst := destinations[r.state.position]; dst != nil {
			r.state.position = *dst
			r.revised = true
			Switches.Add(1)
		}
	case r.revised && committed == 4:
		// Both replies committed. Finish close and release on the original
		// worker at the current continuation, without repeating a send.
		if dst := original[r.state.position]; dst != nil {
			r.state.position = *dst
			r.revised = false
			Restores.Add(1)
		}
	}
	if r.revised {
		return revised.StepAt(&r.state.position, host)
	}
	return r.state.Step(host)
}
