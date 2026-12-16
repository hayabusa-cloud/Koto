// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen_test

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
)

func TestPortPair(t *testing.T) {
	base := "../../examples/ports"
	read := func(name string) []byte {
		t.Helper()
		b, err := os.ReadFile(filepath.Join(base, name))
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	dir := t.TempDir()
	write := func(name string, b []byte) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), b, 0600); err != nil {
			t.Fatal(err)
		}
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	write("go.mod", []byte("module example.org/ports\n\ngo 1.27\n\nrequire code.hybscloud.com/koto v0.0.0\nreplace code.hybscloud.com/koto => "+root+"\n"))
	for _, file := range []string{"table.go", "table_test.go", "relay_host.go", "relay_test.go"} {
		write(file, read("testdata/"+file))
	}
	write("calls.json", read("calls.json"))
	for _, role := range []string{"player", "court", "relay"} {
		p, err := lang.ReadProtocol(role+".koto", read(role+".koto"))
		if err != nil {
			t.Fatal(err)
		}
		b, err := gogen.ReadPortBinding(bytes.NewReader(read(role+".json")), p)
		if err != nil {
			t.Fatal(err)
		}
		code, err := gogen.GeneratePort(p, b)
		if err != nil {
			t.Fatal(err)
		}
		name := role + ".go"
		if _, err := gogen.CheckPortHost(t.Context(), dir, filepath.Join(dir, name), code, b); err != nil {
			t.Fatal(err)
		}
		write(name, code)
	}
	cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", "-v", ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOWORK=off", "GOPROXY=off")
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, b)
	}
}
