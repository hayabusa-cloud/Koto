// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package protocol

// VoteCursor reads the low bit of a QUIC variable-length integer. Its zero
// value starts a new ballot. A pending cursor can be passed to another reader.
type VoteCursor struct {
	missing uint8
}

// VoteStep describes how far to advance the owner of the borrowed input.
// After that advance succeeds, keep Next. When Ready is true, Yes is the
// ballot and any unread bytes belong to the next field.
type VoteStep struct {
	Next  VoteCursor
	Used  int
	Ready bool
	Yes   bool
}

// Step reads two consecutive spans of one stream without retaining either.
func (c VoteCursor) Step(first, second []byte) VoteStep {
	if len(first) == 0 {
		first, second = second, nil
	}
	if len(first) == 0 {
		return VoteStep{Next: c}
	}
	need := int(c.missing)
	if need == 0 {
		head := first[0]
		need = 1 << (head >> 6)
		if need == 1 {
			return VoteStep{Used: 1, Ready: true, Yes: head&1 != 0}
		}
	}
	if need <= len(first) {
		return VoteStep{Used: need, Ready: true, Yes: first[need-1]&1 != 0}
	}
	inSecond := need - len(first)
	if inSecond <= len(second) {
		return VoteStep{Used: need, Ready: true, Yes: second[inSecond-1]&1 != 0}
	}
	return VoteStep{
		Next: VoteCursor{missing: uint8(inSecond - len(second))},
		Used: len(first) + len(second),
	}
}
