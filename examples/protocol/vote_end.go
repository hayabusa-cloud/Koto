// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package protocol

// VoteEnd records a ballot's end modulo nine. Keep it with the field's
// identity while the owner's stream cursor is within that field or at its
// end. The same receipt covers every cut, including a retry of the last read.
type VoteEnd struct {
	word uint8
}

// EndAt derives the receipt from a Step and its starting stream offset.
// A step with no input supplies no receipt. Install it before consuming
// the first bytes if a replacement worker will rely on it.
func (s VoteStep) EndAt(offset uint64) (VoteEnd, bool) {
	if s.Used == 0 {
		return VoteEnd{}, false
	}
	widthLeft := uint64(s.Used) + uint64(s.Next.missing)
	return VoteEnd{word: uint8((offset%9 + widthLeft) % 9)}, true
}

// Remaining returns the distance from this field's acknowledged offset to
// its end, including bytes that have yet to arrive.
func (e VoteEnd) Remaining(offset uint64) int {
	return int((uint64(e.word) + 9 - offset%9) % 9)
}

// Cursor resumes the ballot at the owner's acknowledged offset. At the end,
// it returns false. The application then reads its previously recorded vote.
func (e VoteEnd) Cursor(offset uint64) (VoteCursor, bool) {
	left := e.Remaining(offset)
	return VoteCursor{missing: uint8(left)}, left != 0
}
