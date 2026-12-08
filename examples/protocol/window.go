// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package protocol contains Go source examples for Koto's protocol checks.
package protocol

import "errors"

var (
	ErrFlowControlError    = errors.New("invalid flow-control amount")
	ErrFlowControlExhaust  = errors.New("insufficient flow-control credit")
	ErrFlowControlOverflow = errors.New("flow-control window overflow")
)

// FlowWindow holds signed HTTP/2 credit under exclusive access.
type FlowWindow struct {
	size int32
}

func (w *FlowWindow) Consume(n int32) error {
	if n < 0 {
		return ErrFlowControlError
	}
	if w.size < n && n != 0 {
		return ErrFlowControlExhaust
	}
	w.size -= n
	return nil
}

func (w *FlowWindow) Update(increment int32) error {
	if increment <= 0 {
		return ErrFlowControlError
	}
	newSize := int64(w.size) + int64(increment)
	if newSize > 0x7fffffff {
		return ErrFlowControlOverflow
	}
	w.size = int32(newSize)
	return nil
}
