// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"os"
	"path/filepath"
	"syscall"
	"testing"
)

func TestExportPreservesNamedPipe(t *testing.T) {
	binary := cliBinary(t)
	for _, dest := range []string{"image", "proof"} {
		t.Run(dest, func(t *testing.T) {
			image := filepath.Join(t.TempDir(), "echo.kir")
			proof := image + ".proof.lean"
			pipe, other := image, proof
			if dest == "proof" {
				pipe, other = proof, image
			}
			if err := syscall.Mkfifo(pipe, 0600); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(other, []byte("previous"), 0600); err != nil {
				t.Fatal(err)
			}
			cmd := proofCommand(t, binary, "ir", "-o", image, "../../examples/branching/echo.koto")
			out, err := cmd.CombinedOutput()
			if err == nil || !bytes.Contains(out, []byte(pipe)) || !bytes.Contains(out, []byte("regular file")) {
				t.Errorf("expected rejection of %s, got %v\n%s", pipe, err, out)
			}
			if info, err := os.Lstat(pipe); err != nil || info.Mode()&os.ModeNamedPipe == 0 {
				t.Errorf("named pipe replaced: %v, %v", info, err)
			}
			if data, err := os.ReadFile(other); err != nil || string(data) != "previous" {
				t.Errorf("changed %s after rejection: %v", other, err)
			}
		})
	}
}
