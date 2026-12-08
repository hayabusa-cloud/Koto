// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func validatorBinary(t *testing.T) string {
	t.Helper()
	binary := filepath.Join(t.TempDir(), "koto-validate")
	cmd := exec.CommandContext(t.Context(), "go", "build", "-buildvcs=false", "-o", binary, ".")
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build validator: %v\n%s", err, output)
	}
	return binary
}

func TestUsageWithoutToolchains(t *testing.T) {
	binary := validatorBinary(t)
	root := t.TempDir()
	stage := t.TempDir()
	t.Setenv("PATH", t.TempDir())
	t.Setenv("TMPDIR", stage)
	missing := filepath.Join(root, "missing")
	for _, args := range [][]string{{"-h"}, {"--help"}, {"-root", missing, "-h"}} {
		cmd := exec.CommandContext(t.Context(), binary, args...)
		cmd.Dir = root
		var out, diagnostic bytes.Buffer
		cmd.Stdout, cmd.Stderr = &out, &diagnostic
		if err := cmd.Run(); err != nil || diagnostic.Len() != 0 || !strings.Contains(out.String(), "Usage: koto-validate") || !strings.Contains(out.String(), "-static") {
			t.Fatalf("help %v: %v\nstdout: %s\nstderr: %s", args, err, &out, &diagnostic)
		}
	}
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"-unknown"}, "run 'koto-validate -h'"},
		{[]string{"-root"}, "flag needs an argument"},
		{[]string{"-timeout", "invalid"}, "invalid value"},
		{[]string{"-lobby=unknown"}, "expected pipe, tcp, sess"},
		{[]string{"-static", "-lobby"}, "select different checks"},
		{[]string{"-static", "-lobby=sess"}, "select different checks"},
		{[]string{"-root", missing, "-timeout", "0"}, "timeout must be positive"},
		{[]string{"-root", missing, "-timeout", "-1s"}, "timeout must be positive"},
		{[]string{"-root", missing, "extra"}, "use -root"},
	} {
		cmd := exec.CommandContext(t.Context(), binary, tc.args...)
		cmd.Dir = root
		var out, diagnostic bytes.Buffer
		cmd.Stdout, cmd.Stderr = &out, &diagnostic
		err := cmd.Run()
		var exit *exec.ExitError
		if !errors.As(err, &exit) || exit.ExitCode() != 1 || out.Len() != 0 || !strings.Contains(diagnostic.String(), "koto-validate: ") || !strings.Contains(diagnostic.String(), tc.want) {
			t.Fatalf("arguments %v: %v\nstdout: %s\nstderr: %s", tc.args, err, &out, &diagnostic)
		}
	}
	for _, dir := range []string{root, stage} {
		entries, err := os.ReadDir(dir)
		if err != nil || len(entries) != 0 {
			t.Fatalf("help or rejected arguments wrote files: %v; %v", entries, err)
		}
	}
	for name, data := range map[string]string{
		"README.md": "# Example\n", "source.go": "package example\n", "source.koto": "session none;\nreturn ();\n",
	} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.CommandContext(t.Context(), binary, "-static", "-lobby=false", "-root", root)
	cmd.Dir = stage
	var out, diagnostic bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &diagnostic
	if err := cmd.Run(); err != nil || diagnostic.Len() != 0 || !strings.Contains(out.String(), "PASS static: 1 Go and 1 Koto files formatted") {
		t.Fatalf("static without tools: %v\nstdout: %s\nstderr: %s", err, &out, &diagnostic)
	}
}

func TestModuleIdentity(t *testing.T) {
	binary := validatorBinary(t)
	for _, tc := range []struct{ name, module, want string }{
		{"canonical", "module code.hybscloud.com/koto\ngo 1.27\n", "undefined: moduleCheckReached"},
		{"header", "// Module comment.\nmodule code.hybscloud.com/koto\ngo 1.27\n", "undefined: moduleCheckReached"},
		{"directive order", "go 1.27\nmodule code.hybscloud.com/koto\n", "undefined: moduleCheckReached"},
		{"quoted path", "module \"code.hybscloud.com/koto\"\ngo 1.27\n", "undefined: moduleCheckReached"},
		{"wrong module", "module test.local/other\ngo 1.27\n", "must name a Koto source distribution"},
		{"missing module", "go 1.27\n", "must name a Koto source distribution"},
		{"malformed", "module code.hybscloud.com/koto\ninvalid directive\n", "unknown directive"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			files := map[string]string{
				"go.mod":    tc.module,
				"README.md": "# Example\n[Source](source.go)\n",
				// A type error stops acceptance after module parsing and static checks.
				"source.go": "package example\n\nvar _ = moduleCheckReached\n",
			}
			for name, contents := range files {
				if err := os.WriteFile(filepath.Join(root, name), []byte(contents), 0600); err != nil {
					t.Fatal(err)
				}
			}
			cmd := exec.CommandContext(t.Context(), binary, "-root", root)
			output, err := cmd.CombinedOutput()
			if err == nil || !strings.Contains(string(output), tc.want) {
				t.Fatalf("expected %q: %v\n%s", tc.want, err, output)
			}
			for name, contents := range files {
				data, err := os.ReadFile(filepath.Join(root, name))
				if err != nil || string(data) != contents {
					t.Fatalf("acceptance changed %s: %v", name, err)
				}
			}
		})
	}
}

func TestNestedTemporaryDirectory(t *testing.T) {
	binary := validatorBinary(t)
	root := t.TempDir()
	for name, contents := range map[string]string{
		"go.mod":    "module code.hybscloud.com/koto\ngo 1.27\n",
		"README.md": "# Example\n",
	} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	temporary := filepath.Join(root, "tmp")
	if err := os.Mkdir(temporary, 0700); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), binary, "-root", root)
	cmd.Env = append(os.Environ(), "TMPDIR="+temporary)
	output, err := cmd.CombinedOutput()
	if err == nil || !strings.Contains(string(output), "outside source") {
		t.Fatalf("nested temporary directory was not rejected: %v\n%s", err, output)
	}
	entries, err := os.ReadDir(temporary)
	if err != nil || len(entries) != 0 {
		t.Fatalf("stage not cleaned up: %v; %v", entries, err)
	}
}
