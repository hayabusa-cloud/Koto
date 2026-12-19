// ©Hayabusa Cloud Co., Ltd. 2025. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package iobuf

import (
	"unsafe"
)

// IoVec describes one memory region using the 64-bit Linux iovec layout.
// Keep the descriptors and the memory they reference alive and at stable
// addresses until the operation finishes using them.
type IoVec struct {
	Base *byte  // Starting address of the memory block
	Len  uint64 // Number of bytes to transfer
}

// IoVecFromBytesSlice builds one descriptor per slice using its current
// length in bytes. The descriptors share the original bytes.
// Empty input returns nil.
func IoVecFromBytesSlice(iov [][]byte) []IoVec {
	if len(iov) == 0 {
		return nil
	}
	vec := make([]IoVec, len(iov))
	for i := range iov {
		vec[i] = IoVec{Base: unsafe.SliceData(iov[i]), Len: uint64(len(iov[i]))}
	}
	return vec
}

// IoVecAddrLen returns the address of the first descriptor and the number
// of descriptors. Empty input returns (0, 0).
//
// The uintptr does not keep vec or its buffers alive. The caller must
// preserve both for as long as the operation uses them.
func IoVecAddrLen(vec []IoVec) (addr uintptr, n int) {
	if len(vec) == 0 {
		return 0, 0
	}
	addr, n = uintptr(unsafe.Pointer(unsafe.SliceData(vec))), len(vec)
	return
}

// IoVecFrom builds one descriptor per array in buffers. Each descriptor
// covers the entire array and shares its storage. Empty input returns nil.
func IoVecFrom[T BufferType](buffers []T) []IoVec {
	if len(buffers) == 0 {
		return nil
	}
	vec := make([]IoVec, len(buffers))
	for i := range buffers {
		vec[i] = IoVec{
			Base: (*byte)(unsafe.Pointer(&buffers[i])),
			Len:  uint64(unsafe.Sizeof(buffers[i])),
		}
	}
	return vec
}

// IoVecFromRegisteredBuffers builds one descriptor per [RegisterBuffer].
// Each descriptor points to the original buffer. Empty input returns nil.
func IoVecFromRegisteredBuffers(buffers []RegisterBuffer) []IoVec {
	if len(buffers) == 0 {
		return nil
	}
	vec := make([]IoVec, len(buffers))
	for i := range buffers {
		vec[i] = IoVec{Base: (*byte)(unsafe.Pointer(&buffers[i])), Len: registerBufferSize}
	}
	return vec
}
