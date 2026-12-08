// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package archive

import (
	"code.hybscloud.com/iox"
	"code.hybscloud.com/takt"
	"code.hybscloud.com/urex"
)

type Key struct{ Token, Generation uint64 }

// Archive uses the payload only between the arrival of East and West.
func Archive(b *urex.Backend, payload []byte, grants map[string]map[Key]bool, key Key, fd int32, offset int64) (takt.Token, []byte, error) {
	east := grants["east"][key]
	if !east || grants["west"][key] {
		return 0, nil, iox.ErrWouldBlock
	}
	token, err := b.Submit(urex.WriteOp{FD: fd, Offset: offset, Buf: payload})
	return token, payload, err
}

// Mark writes independent storage and returns the allocation kept until completion.
func Mark(b *urex.Backend, payload []byte, grants map[string]map[Key]bool, key Key, fd int32, offset int64) (takt.Token, []byte, error) {
	marker := []byte{0xa5}
	token, err := b.Submit(urex.WriteOp{FD: fd, Offset: offset, Buf: marker})
	return token, marker, err
}
