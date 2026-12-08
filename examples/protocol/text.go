// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package protocol

import "errors"

var (
	ErrPayloadLimit      = errors.New("invalid control frame")
	ErrProtocolViolation = errors.New("unexpected data frame")
	ErrMessageTooLong    = errors.New("message exceeds its limit")
	ErrBufferFull        = errors.New("insufficient assembly capacity")
)

const OpContinuation = 0

type decodedHeader struct {
	opcode              uint8
	fin, masked, parsed bool
	length, left        uint64
	header              [14]byte
	keyOffset           int
	key                 [4]byte
}

// Conn holds the receive state used by the message and assembly limits.
type Conn struct {
	input                     decodedHeader
	opts                      struct{ MaxMessage, AssemblyBytes int }
	messageOpen, messageBegin bool
	messageOpcode             uint8
	messageBytes              uint64
	assembly                  []byte
	utf                       utf8State
}

// The caller has decoded the frame header and located any four-byte mask key.
func (c *Conn) parseHeader() error {
	x := &c.input
	h, pos := x.header[:], x.keyOffset
	if x.opcode >= 8 {
		if !x.fin || x.length > 125 {
			return ErrPayloadLimit
		}
	} else {
		if x.opcode == OpContinuation {
			if !c.messageOpen {
				return ErrProtocolViolation
			}
		} else {
			if c.messageOpen {
				return ErrProtocolViolation
			}
			c.messageOpen, c.messageBegin, c.messageOpcode = true, true, x.opcode
			c.messageBytes = 0
			c.utf = utf8State{}
			c.assembly = c.assembly[:0]
		}
		if x.length > uint64(c.opts.MaxMessage)-c.messageBytes {
			return ErrMessageTooLong
		}
		c.messageBytes += x.length
		if c.opts.AssemblyBytes > 0 && c.messageBytes > uint64(cap(c.assembly)) {
			return ErrBufferFull
		}
	}
	if x.masked {
		copy(x.key[:], h[pos:pos+4])
	}
	x.left, x.parsed = x.length, true
	return nil
}

type utf8State struct {
	left      uint8
	low, high byte
}

func (s *utf8State) feed(p []byte) bool {
	for _, b := range p {
		if s.left != 0 {
			if b < s.low || b > s.high {
				return false
			}
			s.left--
			s.low, s.high = 0x80, 0xbf
			continue
		}
		s.low, s.high = 0x80, 0xbf
		switch {
		case b < 0x80:
		case b >= 0xc2 && b <= 0xdf:
			s.left = 1
		case b >= 0xe0 && b <= 0xef:
			s.left = 2
			if b == 0xe0 {
				s.low = 0xa0
			}
			if b == 0xed {
				s.high = 0x9f
			}
		case b >= 0xf0 && b <= 0xf4:
			s.left = 3
			if b == 0xf0 {
				s.low = 0x90
			}
			if b == 0xf4 {
				s.high = 0x8f
			}
		default:
			return false
		}
	}
	return true
}
