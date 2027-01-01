// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package targets_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

// One round calls (view, vote) n times and then vote. The declaration
// order is reversed and vote occurs on both sides of the loop boundary.
const growingUtility = `["koto/roles/1",["vote","view"],["app",["app",["rec",["arr",0,0],["arr",0,0],["lam",0,["app",["app",2,["lam",0,["app",5,["app",6,["app",2,0]]]]],["app",4,["app",1,0]]]]],["lam",0,0]],0]]`

func probeRound(t *testing.T, root, dir, ext string) {
	t.Helper()
	switch ext {
	case "go":
		write(t, dir, "round_test.go", `package endpoint
import ("strings"; "testing")
func TestRound(t *testing.T) {
	view := func(x string) string { return x + "v" }
	vote := func(x string) string { return x + "b" }
	for i := range uint32(24) {
		if KotoApply(".", i, view, vote) != "." + strings.Repeat("vb", int(i)) + "b" { t.Fatal(i) }
	}
}`)
		run(t, dir, "go", "test", "utility.go", "round_test.go")
	case "hpp":
		write(t, dir, "probe.cpp", `#include "utility.hpp"
#include <memory>
#include <string>
int main() {
    using T = std::unique_ptr<std::string>;
    auto view = [](T s) { *s += 'v'; return s; };
    auto vote = [](T s) { *s += 'b'; return s; };
    std::string prefix = ".";
    for (unsigned i = 0; i < 24; ++i) {
        if (*koto::KotoApply(std::make_unique<std::string>("."), i, view, vote) != prefix + 'b') return 1;
        prefix += "vb";
    }
    return 0;
}`)
		binary := filepath.Join(dir, "probe")
		run(t, dir, "c++", "-std=c++17", "-Wall", "-Werror", "-o", binary, "probe.cpp")
		run(t, dir, binary)
	case "cs":
		write(t, dir, "Probe.cs", `public class Probe {
    public static int Main() {
        string prefix = ".";
        for (uint i = 0; i < 24; i++) {
            if (KotoUtility.KotoApply(".",i,x => x+"v",x => x+"b") != prefix+"b") return 1;
            prefix += "vb";
        }
        return 0;
    }
}`)
		runCSharp(t, dir)
	case "ts", "wasm":
		bind := `import { KotoApply } from './utility.ts';
const apply = (x, i) => KotoApply(x, i, view, vote);
assert.throws(() => apply('.', -1), RangeError);
`
		if ext == "wasm" {
			testRoundBindings(t, root, dir)
			bind = `import {readFileSync} from 'node:fs';
const {instance} = await WebAssembly.instantiate(readFileSync('utility.wasm'),{roles:{role0:view,role1:vote}});
const apply = instance.exports.KotoApply;
`
		}
		write(t, dir, "probe.mjs", `import assert from 'node:assert/strict';
let count = 0, stop = false;
const view = x => { count++; if (stop) throw Error('paused'); return x+'v' };
const vote = x => { count++; return x+'b' };
`+bind+`
for (let i=0; i<24; i++) assert.equal(apply('.',i),'.'+'vb'.repeat(i)+'b');
count = 0; stop = true;
assert.throws(() => apply('.',2), /paused/);
assert.equal(count,1);
`)
		run(t, dir, "node", "probe.mjs")
	default:
		t.Fatalf("unknown round target %q", ext)
	}
}

func testRoundBindings(t *testing.T, root, dir string) {
	t.Helper()
	module := filepath.Join(dir, "utility.wasm")
	wasm, err := os.ReadFile(module)
	if err != nil {
		t.Fatal(err)
	}
	// Both programs flatten to view, vote, vote in round one. Only the
	// first has the right cut between the repeated and final calls.
	shifted := strings.Replace(growingUtility, `["app",5,["app",6,["app",2,0]]]`, `["app",6,["app",2,0]]`, 1)
	shifted = strings.Replace(shifted, `["app",4,["app",1,0]]`, `["app",4,["app",4,["app",1,0]]]`, 1)
	for _, tc := range []struct{ src, want string }{
		{growingUtility, `["view","vote"]`},
		{strings.ReplaceAll(growingUtility, "vote", "view"), `["view","view"]`},
		{shifted, ""},
	} {
		cert, err := lang.UtilityBindingCertificate([]byte(tc.src), wasm, 0, "round")
		if err != nil {
			t.Fatal(err)
		}
		write(t, dir, "Round.lean", cert)
		write(t, dir, "round.kir", tc.src)
		table := filepath.Join(t.TempDir(), "table.json")
		args := []string{"env", "lean", "-DwarningAsError=true", "--run", filepath.Join(dir, "Round.lean"),
			filepath.Join(dir, "round.kir"), module, table}
		if tc.want == "" {
			rejectBinding(t, root, args, "does not admit a static binding")
			continue
		}
		run(t, root, "lake", args...)
		got, err := os.ReadFile(table)
		if err != nil || strings.TrimSpace(string(got)) != tc.want {
			t.Fatalf("expected bindings %s, got %q (%v)", tc.want, got, err)
		}
	}
}
