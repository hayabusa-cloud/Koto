// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package targets_test

import (
	"bytes"
	"os"
	"path/filepath"
	"strconv"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func testResume(t *testing.T, root string, extensions []string) {
	dir := t.TempDir()
	input := func(name string) []byte {
		t.Helper()
		data, err := os.ReadFile(filepath.Join("..", "lobby", "referee", name))
		if err != nil {
			t.Fatal(err)
		}
		write(t, dir, name, string(data))
		return data
	}
	a, b := input("single.kir"), input("double.kir")
	routes := input("routes.json")
	cert, err := lang.RouteCertificate(a, routes)
	if err != nil {
		t.Fatal(err)
	}
	write(t, dir, "Resume.lean", cert)
	for _, ext := range extensions {
		t.Run(ext, func(t *testing.T) {
			out := t.TempDir()
			module := filepath.Join(out, "utility."+ext)
			run(t, root, "lake", "env", "lean", "-DwarningAsError=true", "--run",
				filepath.Join(dir, "Resume.lean"), filepath.Join(dir, "single.kir"), filepath.Join(dir, "routes.json"), module)
			if ext == "wasm" {
				wasm, err := os.ReadFile(module)
				if err != nil {
					t.Fatal(err)
				}
				probeInstallation(t, root, out, a, routes, wasm)
				for i, src := range [][]byte{a, b} {
					for phase := range i + 2 {
						cert, err := lang.ResumeBindingCertificate(src, wasm, uint64(phase))
						if err != nil {
							t.Fatal(err)
						}
						write(t, out, "Bind.lean", cert)
						write(t, out, "input.kir", string(src))
						path := strconv.Itoa(i+2) + "-" + strconv.Itoa(phase) + ".json"
						run(t, root, "lake", "env", "lean", "-DwarningAsError=true", "--run",
							filepath.Join(out, "Bind.lean"), filepath.Join(out, "input.kir"), module, filepath.Join(out, path))
					}
				}
			}
			probeResume(t, out, ext)
		})
	}
}

// Start both installations after a reply. Retain the table over a
// second invocation, passing the first result through every callback.
func probeResume(t *testing.T, dir, ext string) {
	t.Helper()
	switch ext {
	case "go":
		write(t, dir, "resume_test.go", `package endpoint
import "testing"
func TestApply(t *testing.T) {
	c := func(x string) string { return x+"c" }
	s := func(x string) string { return x+"s" }
	a,b := ".", "."
	for range 2 {
		a = KotoApply(a,s,c,s,c,s,c)
		b = KotoApply(b,c,s,c,c,s,c)
	}
	if a != ".scscscscscsc" || b != ".csccsccsccsc" { t.Fatal(a,b) }
}`)
		run(t, dir, "go", "test", "utility.go", "resume_test.go")
	case "hpp":
		write(t, dir, "probe.cpp", `#include "utility.hpp"
#include <memory>
#include <string>
int main() {
    using T = std::unique_ptr<std::string>;
    auto c = [](T x) { *x += 'c'; return x; };
    auto s = [](T x) { *x += 's'; return x; };
    auto a = std::make_unique<std::string>("."), b = std::make_unique<std::string>(".");
    for (int i = 0; i < 2; ++i) {
        a = koto::KotoApply(std::move(a),s,c,s,c,s,c);
        b = koto::KotoApply(std::move(b),c,s,c,c,s,c);
    }
    return *a != ".scscscscscsc" || *b != ".csccsccsccsc";
}`)
		binary := filepath.Join(dir, "probe")
		run(t, dir, "c++", "-std=c++17", "-Wall", "-Werror", "-o", binary, "probe.cpp")
		run(t, dir, binary)
	case "cs":
		write(t, dir, "Probe.cs", `using System;
public class Probe {
    public static int Main() {
        Func<string,string> c = x => x+"c", s = x => x+"s";
        string a = ".", b = ".";
        for (int i = 0; i < 2; ++i) {
            a = KotoUtility.KotoApply(a,s,c,s,c,s,c);
            b = KotoUtility.KotoApply(b,c,s,c,c,s,c);
        }
        return a == ".scscscscscsc" && b == ".csccsccsccsc" ? 0 : 1;
    }
}`)
		runCSharp(t, dir)
	case "ts", "wasm":
		install := `import {KotoApply} from './utility.ts';
const install = async (n,t,w) => {
    const slots = [...w.slice(0,6)].map(r => r === 'c' ? camera : score);
    return x => KotoApply(x,...slots);
};`
		if ext == "wasm" {
			install = `import {readFileSync} from 'node:fs';
const module = await WebAssembly.compile(readFileSync('utility.wasm'));
const install = async (n,t) => {
    const names = JSON.parse(readFileSync(n+'-'+t+'.json','utf8'));
    const roles = Object.fromEntries(names.map((r,i) => ['role'+i,{camera,score}[r]]));
    return (await WebAssembly.instantiate(module,{roles})).exports.KotoApply;
};`
		}
		write(t, dir, "probe.mjs", `import assert from 'node:assert/strict';
const camera = x => x+'c', score = x => x+'s';
`+install+`
for (const pattern of ['cs','ccs']) {
    for (let t=0; t<pattern.length; ++t) {
        const expected = pattern.repeat(8).slice(t,t+12);
        const apply = await install(pattern.length,t,expected);
        assert.equal(apply(apply('.')),'.'+expected);
    }
}`)
		run(t, dir, "node", "probe.mjs")
	default:
		t.Fatalf("unknown resume target %q", ext)
	}
}

// Install a permuted binary using only the report sent across each edge.
// The expected callback word comes from the four lobby roles.
func probeInstallation(t *testing.T, root, dir string, input, routes, wasm []byte) {
	t.Helper()
	module := bytes.Clone(wasm)
	for i, slot := range []byte{4, 0, 5, 3, 2, 1} {
		pos := len(module) - 12 + 2*i
		if module[pos-1] != 0x10 || int(module[pos]) != i {
			t.Fatalf("expected call to import %d", i)
		}
		module[pos] = slot
	}
	proof, err := lang.RouteBindingCertificate(input, routes, module)
	if err != nil {
		t.Fatal(err)
	}
	write(t, dir, "Install.lean", proof)
	write(t, dir, "permuted.wasm", string(module))
	write(t, dir, "single.kir", string(input))
	write(t, dir, "routes.json", string(routes))
	run(t, root, "lake", "env", "lean", "-DwarningAsError=true", "--run",
		filepath.Join(dir, "Install.lean"), filepath.Join(dir, "single.kir"), filepath.Join(dir, "routes.json"),
		filepath.Join(dir, "permuted.wasm"), filepath.Join(dir, "installation.json"))
	installer, err := os.ReadFile(filepath.Join("..", "lobby", "referee", "resume", "install.mjs"))
	if err != nil {
		t.Fatal(err)
	}
	write(t, dir, "install.mjs", string(installer))
	write(t, dir, "routes.mjs", `import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {install} from './install.mjs';
const plan = JSON.parse(readFileSync('installation.json','utf8'));
const module = await WebAssembly.compile(readFileSync('permuted.wasm'));
const callbacks = {camera: x => x+'c', score: x => x+'s', inspect: x => x+'i'};
assert.deepEqual(plan.offsets,[1,5,4,3,0,2]);
assert.deepEqual(plan.sites.map(s => s.retain),[6,6,3,1]);
for (const [from, source] of plan.sites.entries()) {
    for (let rank = 0; rank < source.retain; ++rank) {
        for (const to of source.next) {
            const received = rank % plan.sites[to].retain;
            const apply = await install(module, plan, to, received, callbacks);
            const pattern = ['cs','i','ccs','i'][to];
            assert.equal(apply(apply('.')), '.'+pattern.repeat(18).slice(rank,rank+12));
        }
    }
}`)
	run(t, dir, "node", "routes.mjs")
}
