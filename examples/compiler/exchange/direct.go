// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package exchange

// Direct is the handwritten baseline for the same four-action polling plan.
type Direct struct{ position uint32 }

func (s *Direct) Step(host *Host) (progress uint64, result bool, done bool, err error) {
	switch s.position {
	case 0:
		progress, err := host.SendBool(true)
		if err != nil {
			return progress, false, false, err
		}
		s.position = 1
		return progress, false, false, nil
	case 1:
		progress, err := host.ReceiveUnit()
		if err != nil {
			return progress, false, false, err
		}
		s.position = 2
		return progress, false, false, nil
	case 2:
		progress, err := host.CloseSession()
		if err != nil {
			return progress, false, false, err
		}
		s.position = 3
		return progress, false, false, nil
	case 3:
		progress, err := host.ReleasePayload()
		if err != nil {
			return progress, false, false, err
		}
		s.position = 4
		return progress, true, true, nil
	}
	return 0, true, true, nil
}
