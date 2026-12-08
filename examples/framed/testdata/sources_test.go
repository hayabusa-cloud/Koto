// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestVendoredReceiptSources(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOPROXY", "off")
	t.Setenv("GOMODCACHE", t.TempDir())
	dir := t.TempDir()
	const host = "package framed\nimport _ \"code.hybscloud.com/urex\"\n"
	const provider = "package urex\n"
	const edit = "// Editor copy.\n"
	const pkg = "vendor/code.hybscloud.com/urex/"
	for name, data := range map[string]string{
		"go.mod":             "module example.org/framed\ngo 1.27\nrequire code.hybscloud.com/urex v0.0.0-beta1\n",
		"vendor/modules.txt": "# code.hybscloud.com/urex v0.0.0-beta1\n## explicit; go 1.27\ncode.hybscloud.com/urex\n",
		"host.go":            host,
		pkg + "native.go":    provider,
		pkg + "unused.go":    "//go:build ignore\n\n" + provider,
		"host.txt":           host + edit,
		"native.txt":         provider + edit,
		"editor view.json":   `{"Replace":{"host.go":"host.txt","vendor/code.hybscloud.com/urex/native.go":"native.txt"}}`,
	} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, tc := range []struct{ name, flags, suffix string }{
		{"automatic vendor", "", ""},
		{"vendor with overlay", "-mod=vendor '-overlay=editor view.json'", edit},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Setenv("GOFLAGS", tc.flags)
			dst := t.TempDir()
			if err := snapshot(dir, tc.flags, dst); err != nil {
				t.Fatal(err)
			}
			for name, want := range map[string]string{"host.go": host, "provider/native.go": provider} {
				got, err := os.ReadFile(filepath.Join(dst, name))
				if err != nil || string(got) != want+tc.suffix {
					t.Fatalf("%s = %q, error = %v", name, got, err)
				}
			}
			if _, err := os.Stat(filepath.Join(dst, "provider", "unused.go")); !os.IsNotExist(err) {
				t.Fatalf("build-excluded provider file in snapshot: %v", err)
			}
		})
	}
}
