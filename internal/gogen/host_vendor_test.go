// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"code.hybscloud.com/koto/internal/gogen"
)

func TestHostVendorSelection(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOPROXY", "off")
	t.Setenv("GOSUMDB", "off")
	t.Setenv("GOMODCACHE", t.TempDir())
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, flags string
		pass        bool
	}{
		{"automatic", "", true},
		{"explicit", "-mod=vendor", true},
		{"quoted last vendor", "-mod=readonly '--mod=vendor'", true},
		{"last readonly", "'-mod=vendor' --mod=readonly", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Setenv("GOFLAGS", tc.flags)
			dir := t.TempDir()
			files := map[string]string{
				"go.mod":             "module test.local/host\ngo 1.27\nrequire test.local/dependency v1.0.0\n",
				"host.go":            "package host\nimport \"test.local/dependency\"\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) { return dependency.Progress,nil }\n",
				"machine.go":         string(code),
				"vendor/modules.txt": "# test.local/dependency v1.0.0\n## explicit; go 1.27\ntest.local/dependency\n",
				"vendor/test.local/dependency/dependency.go": "package dependency\nconst Progress uint64 = 1\n",
			}
			for name, data := range files {
				path := filepath.Join(dir, name)
				if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			// Compare with Go's selected dependency view, without a module cache.
			cmd := exec.CommandContext(t.Context(), "go", "build", ".")
			cmd.Dir = dir
			if output, err := cmd.CombinedOutput(); (err == nil) != tc.pass {
				t.Fatalf("Go build accepted=%t, want %t: %v\n%s", err == nil, tc.pass, err, output)
			}
			_, err := gogen.CheckHost(t.Context(), dir, filepath.Join(dir, "machine.go"), code, b)
			if (err == nil) != tc.pass {
				t.Fatalf("CheckHost accepted=%t, want %t: %v", err == nil, tc.pass, err)
			}
			for name, want := range files {
				if got, err := os.ReadFile(filepath.Join(dir, name)); err != nil || string(got) != want {
					t.Fatalf("validation changed %s: %v", name, err)
				}
			}
			if _, err := os.Stat(filepath.Join(dir, "go.sum")); !os.IsNotExist(err) {
				t.Fatalf("validation created go.sum: %v", err)
			}
		})
	}
}

func TestHostModuleUpdatesRemainDisabled(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOPROXY", "off")
	t.Setenv("GOSUMDB", "off")
	t.Setenv("GOMODCACHE", t.TempDir())
	t.Setenv("GOFLAGS", "-mod=vendor '--mod=mod'")
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	files := map[string]string{
		"go.mod":                   "module test.local/host\ngo 1.27\nreplace test.local/dependency => ./dependency\n",
		"host.go":                  "package host\nimport \"test.local/dependency\"\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) { return dependency.Progress,nil }\n",
		"dependency/go.mod":        "module test.local/dependency\ngo 1.27\n",
		"dependency/dependency.go": "package dependency\nconst Progress uint64 = 1\n",
	}
	for name, data := range files {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	target := filepath.Join(dir, "machine.go")
	if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err == nil {
		t.Fatal("accepted a host requiring module updates")
	}
	for name, want := range files {
		if got, err := os.ReadFile(filepath.Join(dir, name)); err != nil || string(got) != want {
			t.Fatalf("validation changed %s: %v", name, err)
		}
	}
	if _, err := os.Stat(target); !os.IsNotExist(err) {
		t.Fatalf("validation created output: %v", err)
	}
	// The same fixture builds only after Go is allowed to update go.mod.
	if err := os.WriteFile(target, code, 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), "go", "build", ".")
	cmd.Dir = dir
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Go build with module updates: %v\n%s", err, output)
	}
	if data, err := os.ReadFile(filepath.Join(dir, "go.mod")); err != nil || string(data) == files["go.mod"] {
		t.Fatalf("fixture did not require a module update: %v", err)
	}
}
