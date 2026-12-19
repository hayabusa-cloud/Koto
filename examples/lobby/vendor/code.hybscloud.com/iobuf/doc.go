// ©Hayabusa Cloud Co., Ltd. 2025. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

// Package iobuf provides bounded buffer pools, aligned memory, and
// scatter/gather I/O descriptors for 64-bit systems.
//
// # Acquiring and returning buffers
//
// A [BoundedPool] keeps items in slots and hands out indices. Call
// [BoundedPool.Fill] once and configure [BoundedPool.SetNonblock] before
// sharing the pool. Multiple goroutines can then call [BoundedPool.Get]
// and [BoundedPool.Put] concurrently.
//
// A successful Get gives the caller exclusive use of a slot. Return the
// index to the same pool exactly once, after all application and kernel
// access has ended. Put makes the slot available without clearing its bytes.
//
// By default, Get waits for a free slot and Put waits for room in the index
// queue. In nonblocking mode, either can return iox.ErrWouldBlock. A failed
// Get supplies no usable index. A failed Put leaves the index with the caller.
//
// # Buffer storage
//
// The twelve fixed-size array types range from [PicoBuffer] (32 bytes) to
// [TitanBuffer] (128 MiB). Each tier is four times the preceding size.
// For example, fill a pool from [NewSmallBufferPool] with [NewSmallBuffer]
// to store 2 KiB arrays.
//
// [BoundedPool.Value] returns T by value. For an array, use [BoundedPool.SetValue]
// to store a modified copy. For in-place access, fill a BoundedPool[[]byte]
// with a distinct backing buffer per slot. All views of its bytes must
// expire before the index returns to the pool.
//
// # Aligned memory and vectored I/O
//
// [AlignedMem] aligns one byte slice. [AlignedMemBlocks] splits one allocation
// into aligned blocks. [IoVecFrom] and [IoVecFromBytesSlice] build descriptors
// over existing storage. Keep the descriptors and their backing buffers alive
// and at stable addresses for as long as the I/O operation uses them.
package iobuf
