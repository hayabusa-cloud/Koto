// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestPenaltyKickCLI(t *testing.T) {
	binary := cliBinary(t)
	example := filepath.Join("..", "..", "examples", "penalty-kick")
	dir := t.TempDir()
	image := filepath.Join(dir, "referee.kir")
	target := filepath.Join(dir, "referee.go")
	for _, args := range [][]string{
		{"link", filepath.Join(example, "round.json")},
		{"ir", "-o", image, filepath.Join(example, "referee.koto")},
		{"target", "-o", target, image},
	} {
		if out, err := proofCommand(t, binary, args...).CombinedOutput(); err != nil {
			t.Fatalf("koto %v: %v\n%s", args, err, out)
		}
	}
	if err := os.CopyFS(dir, os.DirFS(filepath.Join(example, "testdata"))); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", "referee.go", "referee_test.go")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("generated referee: %v\n%s", err, out)
	}
}

func TestCheckSavedEndpointIR(t *testing.T) {
	binary := cliBinary(t)
	examples := filepath.Join("..", "..", "examples", "branching")
	source := filepath.Join(examples, "echo.koto")
	relocated := filepath.Join(examples, "echo-relocated.kir")
	dir := t.TempDir()
	image := filepath.Join(dir, "endpoint.kir")
	companion := image + ".proof.lean"
	data, err := os.ReadFile(relocated)
	if err != nil {
		t.Fatal(err)
	}
	export := proofCommand(t, binary, "ir", "-o", image, "-")
	export.Stdin = strings.NewReader(" \t\r\n" + string(data))
	if out, err := export.CombinedOutput(); err != nil {
		t.Fatalf("export relocated endpoint: %v\n%s", err, out)
	}
	read := func(t *testing.T, path string) string {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	write := func(t *testing.T, path, data string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	graph := "\n" + read(t, image) // preserve the author's JSON formatting
	proof := read(t, companion)
	edited := filepath.Join(dir, "echo.koto")
	write(t, edited, read(t, source)+"// New source revision.\n")
	for _, tc := range []struct {
		name, input, graph, proof, diagnostic string
	}{
		{"source permits relocated addresses", source, graph, proof, ""},
		{"image selects those addresses", relocated, graph, proof, ""},
		{"image selects another layout", filepath.Join(examples, "echo.kir"), graph, proof, "instruction layout differs"},
		{"source bytes changed", edited, graph, proof, "embedded source differs"},
		{"return changed", source, strings.Replace(graph, `["return",true]`, `["return",false]`, 1), proof, "differs from the source"},
		{"companion changed", source, graph, proof + "\n", "proof.lean differs"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write(t, image, tc.graph)
			write(t, companion, tc.proof)
			out, err := proofCommand(t, binary, "ir", "-check", "-o", image, tc.input).CombinedOutput()
			if tc.diagnostic == "" {
				if err != nil || !strings.Contains(string(out), "verified ") {
					t.Fatalf("verify: %v\n%s", err, out)
				}
			} else if err == nil || !strings.Contains(string(out), tc.diagnostic) {
				t.Fatalf("expected %q, got %v\n%s", tc.diagnostic, err, out)
			}
			if read(t, image) != tc.graph || read(t, companion) != tc.proof {
				t.Fatal("check changed the saved image or proof")
			}
		})
	}
}
