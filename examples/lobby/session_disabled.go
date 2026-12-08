// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build !koto_sess

package main

import (
	"context"
	"errors"
	"io"
)

func sessionPair(context.Context) (io.ReadWriteCloser, io.ReadWriteCloser, error) {
	return nil, nil, errors.New("sess transport requires the Atomix Go compiler and -tags koto_sess")
}
