// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build linux

package framed_test

import (
	"bytes"
	"context"
	"io"
	"net"
	"os"
	"os/exec"
	"testing"
	"time"
)

// The successor has only a TCP connection to the original owner. It cannot
// access the machine, the receipt or the kernel buffers in that process.
func runPollClient(t *testing.T) bool {
	address := os.Getenv("KOTO_FRAMED_TEST_OWNER")
	if address == "" {
		return false
	}
	conn, err := net.DialTimeout("tcp4", address, 10*time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	if err := conn.SetDeadline(time.Now().Add(20 * time.Second)); err != nil {
		t.Fatal(err)
	}
	for _, want := range []byte{'w', 'r'} {
		if _, err := conn.Write([]byte{'p'}); err != nil {
			t.Fatal(err)
		}
		var reply [1]byte
		if _, err := io.ReadFull(conn, reply[:]); err != nil || reply[0] != want {
			t.Fatalf("owner reply %q, want %q: %v", reply[0], want, err)
		}
	}
	return true
}

func startPollClient(t *testing.T) net.Conn {
	t.Helper()
	listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	if err := listener.SetDeadline(time.Now().Add(10 * time.Second)); err != nil {
		t.Fatal(err)
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 25*time.Second)
	t.Cleanup(cancel)
	cmd := exec.CommandContext(ctx, exe, "-test.run=^TestFramedSend$")
	cmd.Env = append(os.Environ(), "KOTO_FRAMED_TEST_OWNER="+listener.Addr().String())
	var output bytes.Buffer
	cmd.Stdout, cmd.Stderr = &output, &output
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := cmd.Wait(); err != nil {
			t.Errorf("successor process: %v\n%s", err, &output)
		}
	})
	conn, err := listener.AcceptTCP()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	if err := conn.SetDeadline(time.Now().Add(20 * time.Second)); err != nil {
		t.Fatal(err)
	}
	return conn
}

// Poll and answer in the same serialized owner that dispatches target completions.
func pollForClient(t *testing.T, conn net.Conn, w *worker, wantErr error, wantDone bool) {
	t.Helper()
	var request [1]byte
	if _, err := io.ReadFull(conn, request[:]); err != nil || request[0] != 'p' {
		t.Fatalf("successor poll %q: %v", request[0], err)
	}
	reply := w.expect(t, wantErr, wantDone)
	if _, err := conn.Write([]byte{reply}); err != nil {
		t.Fatal(err)
	}
}
