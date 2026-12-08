// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"bytes"
	"context"
	"errors"
	"io"
	"testing"
	"testing/synctest"
)

func TestSessionLiveTables(t *testing.T) {
	testLiveTables(t, "sess")
}

func TestSessionBackpressure(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		left, right, err := sessionPair(t.Context())
		if err != nil {
			t.Fatal(err)
		}
		defer left.Close()
		payload := make([]byte, 256)
		for i := range payload {
			payload[i] = byte(i)
		}
		done := make(chan error, 1)
		go func() {
			_, err := left.Write(payload)
			done <- err
		}()
		synctest.Wait()
		select {
		case err := <-done:
			t.Fatalf("writer finished before the peer drained the bounded queue: %v", err)
		default:
		}
		got := make([]byte, len(payload))
		if _, err := io.ReadFull(right, got); err != nil || !bytes.Equal(got, payload) {
			t.Fatalf("queue retry changed the byte stream: %x, %v", got, err)
		}
		if err := <-done; err != nil {
			t.Fatal(err)
		}
	})
}

func TestSessionAbandonment(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		ctx, cancel := context.WithCancel(t.Context())
		defer cancel()
		left, right, err := sessionPair(ctx)
		if err != nil {
			t.Fatal(err)
		}
		done := make(chan error, 1)
		go func() {
			var b [1]byte
			_, err := left.Read(b[:])
			done <- err
		}()
		synctest.Wait()
		right.Close()
		if err := <-done; !errors.Is(err, io.ErrClosedPipe) {
			t.Fatalf("blocked reader after peer close: %v", err)
		}

		left, _, err = sessionPair(ctx)
		if err != nil {
			t.Fatal(err)
		}
		var n int
		go func() {
			var err error
			n, err = left.Write(make([]byte, 256))
			done <- err
		}()
		synctest.Wait()
		cancel()
		if err := <-done; !errors.Is(err, context.Canceled) || n <= 0 || n >= 256 {
			t.Fatalf("canceled full queue: %d bytes, %v", n, err)
		}
	})
}
