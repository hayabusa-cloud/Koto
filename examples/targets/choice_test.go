// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package targets_test

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
)

func testChoice(t *testing.T, root string, extensions []string) {
	source, err := os.ReadFile("../ports/exit.koto")
	if err != nil {
		t.Fatal(err)
	}
	p, err := lang.ReadProtocol("exit.koto", source)
	if err != nil || p == nil {
		t.Fatalf("exit protocol: %v", err)
	}
	input := t.TempDir()
	image := p.Image()
	write(t, input, "exit.kir", string(image))
	write(t, input, "Exit.lean", p.TargetCertificate(image))
	for _, ext := range extensions {
		t.Run(ext, func(t *testing.T) {
			dir := t.TempDir()
			run(t, root, "lake", "env", "lean", "--run", filepath.Join(input, "Exit.lean"),
				filepath.Join(input, "exit.kir"), filepath.Join(dir, "endpoint."+ext))
			probeChoice(t, dir, ext)
		})
	}
}

// Both obligations on the open exit permit only East (0). With the exit
// closed, North (1) precedes West (2). The send and return share the rule.
func probeChoice(t *testing.T, dir, ext string) {
	t.Helper()
	const ok = `c.KotoOffer() == 2 && c.KotoCommit(closed) == 1 &&
        c.KotoOffer() == 1 && c.KotoValue() == closed && c.KotoCommit(0) == 1 &&
        c.KotoOffer() == 3 && c.KotoCommit(0) == 1 &&
        c.KotoOffer() == 0 && c.KotoValue() == closed`
	probeProtocol(t, dir, ext, strings.ReplaceAll(ok, "closed", "0"), strings.ReplaceAll(ok, "closed", "1"))
}

// Wrong senders must leave the entire offer intact, even when the reply
// would poison the receive on its own route. Exercise all nine bid pairs.
func testLinked(t *testing.T, root string, extensions []string) {
	path, err := filepath.Abs("../framed/testdata/award/round.json")
	if err != nil {
		t.Fatal(err)
	}
	client, err := link.PrepareClient(path, "table", "")
	if err != nil {
		t.Fatal(err)
	}
	input := t.TempDir()
	write(t, input, "Table.lean", client.Proof)
	const ok = `c.KotoOffer() == 2 && c.KotoPeer() == 2 && c.KotoCommitAt(0, 3, 3) == 0 &&
        c.KotoExchange() == 0 && c.KotoCommitExchange(1, 2, 3) == 0 && c.KotoCommitExchange(0, 3, 3) == 0 &&
        c.KotoPosition() == 0 && c.KotoCommitExchange(0, 2, north) == 1 &&
        c.KotoPeer() == 3 && c.KotoCommit(2, north) == 0 && c.KotoCommitAt(0, 3, 3) == 0 &&
        c.KotoPosition() == 1 && c.KotoExchange() == 1 && c.KotoCommitAt(1, 3, south) == 1 &&
        c.KotoCommitExchange(c.KotoExchange(), 0, 0) == 0 &&
        c.KotoPeer() == 0 && c.KotoOffer() == 5 && c.KotoCommit(2, 0) == 0 && c.KotoCommit(0, 0) == 1 &&
        c.KotoPeer() == 2 && c.KotoValue() == winner && c.KotoCommitAt(0, 2, north) == 0 &&
        c.KotoExchange() == 2 && c.KotoCommitExchange(0, 2, 0) == 0 &&
        c.KotoCommit(3, 0) == 0 && c.KotoCommitExchange(2, 2, 0) == 1 &&
        c.KotoPeer() == 3 && c.KotoExchange() == 3 && c.KotoValue() == winner && c.KotoCommit(3, 0) == 1 &&
        c.KotoPeer() == 0 && c.KotoOffer() == 3 && c.KotoCommit(0, 0) == 1 &&
        c.KotoPeer() == 0 && c.KotoOffer() == 4 && c.KotoCommit(0, 0) == 1 &&
        c.KotoPeer() == 0 && c.KotoOffer() == 0 && c.KotoCommit(0, 0) == 0 && c.KotoValue() == winner`
	var checks []string
	for north := range 3 {
		for south := range 3 {
			winner := north
			if winner == 0 {
				winner = south
			}
			bind := strings.NewReplacer("north", strconv.Itoa(north), "south", strconv.Itoa(south), "winner", strconv.Itoa(winner))
			checks = append(checks, bind.Replace(ok))
		}
	}
	// The same bad rank that was harmless on a stale route is terminal
	// when it belongs to the pending receive.
	checks = append(checks, `c.KotoCommitExchange(0, 2, 3) == 0 &&
        c.KotoPosition() != 0 && c.KotoCommitExchange(0, 2, 1) == 0 &&
        c.KotoCommitExchange(c.KotoExchange(), 0, 0) == 0`)
	for _, ext := range extensions {
		t.Run(ext, func(t *testing.T) {
			dir := t.TempDir()
			run(t, root, "lake", "env", "lean", "--run", filepath.Join(input, "Table.lean"),
				path, filepath.Join(dir, "endpoint."+ext))
			probeProtocol(t, dir, ext, checks...)
		})
	}
}

func testLinkedPair(t *testing.T, root string) {
	dir := t.TempDir()
	source, err := filepath.Abs("../../")
	if err != nil {
		t.Fatal(err)
	}
	run(t, dir, "go", "mod", "init", "example.org/linked")
	run(t, dir, "go", "mod", "edit", "-require=code.hybscloud.com/koto@v0.0.0", "-replace=code.hybscloud.com/koto="+source)
	for _, file := range []string{"table.go", "linked_test.go", "exchange_test.go"} {
		b, err := os.ReadFile(filepath.Join("../ports/testdata", file))
		if err != nil {
			t.Fatal(err)
		}
		write(t, dir, file, string(b))
	}
	path := filepath.Join(source, "examples/ports/pair.json")
	for _, role := range []string{"player", "court"} {
		client, err := link.PrepareClient(path, role, role)
		if err != nil {
			t.Fatal(err)
		}
		out := filepath.Join(dir, role)
		if err := os.Mkdir(out, 0700); err != nil {
			t.Fatal(err)
		}
		write(t, out, "Program.lean", client.Proof)
		run(t, root, "lake", "env", "lean", "--run", filepath.Join(out, "Program.lean"),
			path, filepath.Join(out, "endpoint.go"))
	}
	run(t, dir, "go", "test", ".")
}

func probeProtocol(t *testing.T, dir, ext string, checks ...string) {
	t.Helper()
	// Each case starts from a fresh endpoint. Keep one shared assertion
	// for the five languages so a wrong route cannot pass on just one.
	probes := func(pattern string) string {
		var b strings.Builder
		for i, ok := range checks {
			fmt.Fprintf(&b, pattern+"\n", ok, i+1)
		}
		return b.String()
	}
	switch ext {
	case "go":
		write(t, dir, "endpoint_test.go", "package koto\nimport \"testing\"\nfunc TestProtocol(t *testing.T) {\n"+
			probes("{ var c Endpoint; if !(%s) { t.Fatal(%d) } }")+"}\n")
		run(t, dir, "go", "test", "endpoint.go", "endpoint_test.go")
	case "hpp":
		write(t, dir, "probe.cpp", "#include \"endpoint.hpp\"\nint main() {\n"+
			probes("{ koto::Endpoint c; if (!(%s)) return %d; }")+"}\n")
		probe := filepath.Join(dir, "probe")
		run(t, dir, "c++", "-std=c++17", "-Wall", "-Werror", "-o", probe, "probe.cpp")
		run(t, dir, probe)
	case "cs":
		write(t, dir, "Probe.cs", probes(`{ var c = new Endpoint(); if (!(%s)) throw new System.Exception("case %d"); }`))
		runCSharp(t, dir)
	case "ts", "wasm":
		load := `import {Endpoint} from './endpoint.ts'
const create = () => new Endpoint()`
		if ext == "wasm" {
			load = `import {readFileSync} from 'node:fs'
const mod = await WebAssembly.compile(readFileSync('endpoint.wasm'))
const create = () => new WebAssembly.Instance(mod).exports`
		} else if tsc, err := exec.LookPath("tsc"); err == nil {
			run(t, dir, tsc, "--strict", "--noUncheckedIndexedAccess", "--noEmit", "--target", "ES2022", "endpoint.ts")
		}
		write(t, dir, "probe.mjs", load+"\n"+probes(`{ const c = create(); if (!(%s)) throw new Error("case %d") }`))
		run(t, dir, "node", "probe.mjs")
	default:
		t.Fatalf("unknown target extension %q", ext)
	}
}
