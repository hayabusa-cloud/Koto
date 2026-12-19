// ©Hayabusa Cloud Co., Ltd. 2025. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package iobuf

import "net"

// PageSize is the alignment and block size in bytes for [AlignedMemBlock].
// It defaults to 4096. [AlignedMem] and [AlignedMemBlocks] take an explicit size.
var PageSize uintptr = 4096

// SetPageSize sets [PageSize] to size bytes. Supply a positive size during
// initialization, before any concurrent access to PageSize.
func SetPageSize(size int) {
	PageSize = uintptr(size)
}

// Buffers is an alias for net.Buffers, providing a standard way to group
// multiple byte slices for vectored I/O operations.
type Buffers = net.Buffers

// noCopy is a sentinel type that triggers "go vet" warnings when a
// containing struct is copied by value.
//
// Embedding this type in a struct (e.g., BoundedPool) causes go vet to
// report "copies lock value" when the struct is passed by value or assigned.
// This is a compile-time safety mechanism for types that must not be copied.
//
// The Lock/Unlock methods satisfy the sync.Locker interface, which is
// the detection mechanism used by go vet's copylock analyzer.
type noCopy struct{}

func (*noCopy) Lock()   {}
func (*noCopy) Unlock() {}
