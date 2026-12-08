// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package ready

func (s *Role) Address() uint32 { return s.position }

func DeclinedAt(pc *uint32, host *Host) (uint64, bool, bool, error) {
	machine := Declined{position: *pc}
	progress, value, done, err := machine.Step(host)
	*pc = machine.position
	return progress, value, done, err
}
