// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestCompileAndPreserveOutputOnRejection(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	for name, contents := range map[string]string{
		"go.mod":      "module test.local/cli\ngo 1.26.0\n",
		"host.go":     "package host\ntype Host struct{}\nfunc (*Host) Close()(uint64,error){return 0,nil}\n",
		"source.koto": "session end; close; return true;",
		"host.json":   `{"package":"host","machine":"Machine","host":"Host","methods":{"close":"Close"}}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	args := []string{"compile", "-binding", filepath.Join(dir, "host.json"), "-host", dir, "-o", filepath.Join(dir, "machine.go"), filepath.Join(dir, "source.koto")}
	// The receipt is published last. A collision must also spare the Go
	// target and its proof, even when neither file exists yet.
	receipt := filepath.Join(dir, "machine.go.json")
	if err := os.Rename(filepath.Join(dir, "host.json"), receipt); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(receipt, filepath.Join(dir, "host.json")); err != nil {
		t.Fatal(err)
	}
	if out, err := proofCommand(t, binary, args...).CombinedOutput(); err == nil || !bytes.Contains(out, []byte("would overwrite input")) {
		t.Fatalf("binding aliases receipt: %v\n%s", err, out)
	}
	for _, name := range []string{"machine.go", "machine.go.proof.lean"} {
		if _, err := os.Stat(filepath.Join(dir, name)); !os.IsNotExist(err) {
			t.Fatalf("unexpected %s after rejection: %v", name, err)
		}
	}
	if err := os.Rename(receipt, filepath.Join(dir, "host.json")); err != nil {
		t.Fatal(err)
	}
	cmd := proofCommand(t, binary, args...)
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile: %v\n%s", err, output)
	}
	before := make(map[string][]byte)
	for _, name := range []string{"machine.go", "machine.go.proof.lean", "machine.go.json"} {
		data, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			t.Fatal(err)
		}
		before[name] = data
	}
	var report struct {
		Format      string
		Assumptions []string
	}
	if err := json.Unmarshal(before["machine.go.json"], &report); err != nil {
		t.Fatal(err)
	}
	if report.Format != "koto/F_seq/1" || len(report.Assumptions) == 0 {
		t.Fatal("missing evidence boundary")
	}
	if err := os.WriteFile(filepath.Join(dir, "source.koto"), []byte("session none; close; return true;"), 0600); err != nil {
		t.Fatal(err)
	}
	cmd = proofCommand(t, binary, args...)
	if output, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(output), "end session") {
		t.Fatalf("invalid source accepted: %v\n%s", err, output)
	}
	for name, data := range before {
		after, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil || !bytes.Equal(data, after) {
			t.Fatalf("rejection changed %s", name)
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "source.koto"), []byte("session end; close; return true;"), 0600); err != nil {
		t.Fatal(err)
	}
	hostPath := filepath.Join(dir, "host.go")
	host, err := os.ReadFile(hostPath)
	if err != nil {
		t.Fatal(err)
	}
	broken := strings.Replace(string(host), "package host", "package host\nimport _ \"embed\"\n//go:embed absent.txt\nvar asset string", 1)
	if err := os.WriteFile(hostPath, []byte(broken), 0600); err != nil {
		t.Fatal(err)
	}
	cmd = proofCommand(t, binary, args...)
	if output, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(output), "absent.txt") {
		t.Fatalf("invalid host accepted: %v\n%s", err, output)
	}
	for name, data := range before {
		after, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil || !bytes.Equal(data, after) {
			t.Fatalf("host rejection changed %s", name)
		}
	}
	if err := os.WriteFile(hostPath, host, 0600); err != nil {
		t.Fatal(err)
	}
	cmd = exec.CommandContext(t.Context(), "go", "test", "-timeout", "120s", ".")
	cmd.Dir = dir
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("generated Go does not compile: %v\n%s", err, output)
	}
}
