// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package protocol

// MaskPayload applies a WebSocket mask to a complete frame payload in place.
func MaskPayload(data []byte, key [4]byte) {
	for i := range data {
		data[i] ^= key[i&3]
	}
}
