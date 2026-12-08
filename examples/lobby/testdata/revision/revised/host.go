// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package revised

import "code.hybscloud.com/koto/examples/lobby/wire"

type Host = wire.Port

// StepAt polls the generated machine using the address owned by the driver.
func StepAt(pc *uint32, host *Host) (uint64, bool, bool, error) {
	machine := Revised{position: *pc}
	progress, value, done, err := machine.Step(host)
	*pc = machine.position
	return progress, value, done, err
}
