// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build unix

package main_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestDoctorGoMinimum(t *testing.T) {
	binary := buildCLI(t)
	directive, err := exec.CommandContext(t.Context(), "go", "list", "-m", "-f", "{{.GoVersion}}").Output()
	if err != nil {
		t.Fatal(err)
	}
	minimum := strings.TrimSpace(string(directive))
	dir := t.TempDir()
	// Supply only the go version response. Missing Lean keeps the overall exit nonzero.
	const probe = `#!/bin/sh
[ "$1" = version ] && [ "$GOTOOLCHAIN" = local ] || exit 1
printf 'go version %s linux/amd64\n' "$KOTO_TEST_GO_VERSION"
`
	if err := os.WriteFile(filepath.Join(dir, "go"), []byte(probe), 0750); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", dir)
	t.Setenv("GOTOOLCHAIN", "auto")
	for _, tc := range []struct {
		version   string
		supported bool
	}{
		{"go1.26.10", false},
		{"go" + minimum + "rc1", false},
		{"go" + minimum + ".0", true},
		{"go" + minimum + ".4-atomix", true},
	} {
		t.Run(tc.version, func(t *testing.T) {
			t.Setenv("KOTO_TEST_GO_VERSION", tc.version)
			output, err := exec.CommandContext(t.Context(), binary, "doctor").CombinedOutput()
			reported := "go version " + tc.version + " linux/amd64"
			want := "PASS go: " + reported
			if !tc.supported {
				want = "FAIL go: Go " + minimum + "+ required; found " + reported
			}
			if err == nil || !strings.Contains(string(output), "\n"+want+"\n") {
				t.Fatalf("wanted %q in doctor output, got exit %v\n%s", want, err, output)
			}
		})
	}
}
