// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package exchange_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"os/exec"
	"strconv"
	"strings"
	"testing"
)

// Compare object-code bytes and relocations, excluding debug/source metadata.
// This checks the selected example/toolchain, not all possible host bindings.
func TestDirectCodeLayout(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOTOOLCHAIN", "local")
	cmd := exec.CommandContext(t.Context(), "go", "build", "-gcflags=-S", ".")
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("compile assembly: %v\n%s", err, output)
	}
	extract := func(symbol string) ([]byte, string) {
		t.Helper()
		var code []byte
		var relocations []string
		active, size := false, -1
		for _, line := range strings.Split(string(output), "\n") {
			if strings.HasPrefix(line, symbol+" STEXT ") {
				active = true
				for _, field := range strings.Fields(line) {
					if strings.HasPrefix(field, "size=") {
						size, err = strconv.Atoi(strings.TrimPrefix(field, "size="))
						if err != nil {
							t.Fatal(err)
						}
					}
				}
				continue
			}
			if !active {
				continue
			}
			if line != "" && line[0] != '\t' {
				break
			}
			if strings.HasPrefix(line, "\trel ") {
				relocations = append(relocations, strings.ReplaceAll(line, symbol, "SELF"))
				continue
			}
			before, _, _ := strings.Cut(line, "  ")
			fields := strings.Fields(before)
			if len(fields) < 2 || !strings.HasPrefix(fields[0], "0x") || len(fields[1]) != 2 {
				continue
			}
			chunk, err := hex.DecodeString(strings.Join(fields[1:], ""))
			if err != nil {
				t.Fatal(err)
			}
			code = append(code, chunk...)
		}
		if size <= 0 || len(code) != size {
			t.Fatalf("incomplete object code for %s: %d bytes, size %d", symbol, len(code), size)
		}
		return code, strings.Join(relocations, "\n")
	}
	const prefix = "code.hybscloud.com/koto/examples/compiler/exchange."
	generated, generatedRelocations := extract(prefix + "(*Exchange).Step")
	direct, directRelocations := extract(prefix + "(*Direct).Step")
	if !bytes.Equal(generated, direct) || generatedRelocations != directRelocations {
		t.Fatal("generated and direct object code differ")
	}
	if strings.Contains(generatedRelocations, "runtime.newobject") || strings.Contains(generatedRelocations, "runtime.mallocgc") {
		t.Fatal("allocation in execution")
	}
	t.Logf("identical Step code: %d bytes sha256=%x; identical relocations", len(generated), sha256.Sum256(generated))
}
