// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package targets_test

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

// The declaration order is award, unused, score, and an alias for award.
// Evaluation calls score, award, award. Only two callback bindings survive.
const namedUtility = `["koto/roles/1",["award","unused","score","award"],["app",4,["app",1,["app",3,0]]]]`

// The stem calls score, award, award. Each lap calls poll, notify, notify.
// They have different bindings and the same instruction sequence.
const recurringUtility = `["koto/roles/1",["score","award","poll","notify"],["app",["rec",0,0,["app",1,["app",6,["app",6,["app",5,0]]]]],["app",2,["app",2,["app",1,0]]]]]`

func testUtilities(t *testing.T, root string, extensions []string) {
	t.Helper()
	identity, err := os.ReadFile(filepath.Join("..", "identity.kir"))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name     string
		source   []byte
		hasRoles bool
		block    string
	}{
		{"identity", identity, false, ""},
		{"roles", []byte(namedUtility), true, ""},
		{"stem", []byte(recurringUtility), true, "stem"},
		{"period", []byte(recurringUtility), true, "period"},
		{"round", []byte(growingUtility), true, "round"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			cert, err := lang.UtilityTargetCertificate(tc.source, 8, tc.block)
			if err != nil {
				t.Fatal(err)
			}
			write(t, dir, "input.kir", string(tc.source))
			write(t, dir, "Utility.lean", cert)
			for _, ext := range extensions {
				t.Run(ext, func(t *testing.T) {
					output := t.TempDir()
					run(t, root, "lake", "env", "lean", "-DwarningAsError=true", "--run",
						filepath.Join(dir, "Utility.lean"), filepath.Join(dir, "input.kir"), filepath.Join(output, "utility."+ext))
					if tc.block == "round" {
						probeRound(t, root, output, ext)
						return
					}
					probeUtility(t, output, ext, tc.hasRoles)
					if ext == "wasm" {
						if tc.block == "period" {
							testBlockBindings(t, root, output)
						}
						checkWasmCalls(t, root, output, tc.hasRoles)
						if !tc.hasRoles {
							testOmittedImports(t, root, output, tc.source)
						}
					}
				})
			}
		})
	}
}

func testBlockBindings(t *testing.T, root, dir string) {
	t.Helper()
	module := filepath.Join(dir, "utility.wasm")
	wasm, err := os.ReadFile(module)
	if err != nil {
		t.Fatal(err)
	}
	input := filepath.Join(dir, "recurring.kir")
	write(t, dir, "recurring.kir", recurringUtility)
	for _, block := range []string{"stem", "period"} {
		cert, err := lang.UtilityBindingCertificate([]byte(recurringUtility), wasm, 8, block)
		if err != nil {
			t.Fatal(err)
		}
		write(t, dir, "Bindings.lean", cert)
		run(t, root, "lake", "env", "lean", "-DwarningAsError=true", "--run",
			filepath.Join(dir, "Bindings.lean"), input, module, filepath.Join(dir, block+".json"))
	}
	write(t, dir, "blocks.mjs", `import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const code = await WebAssembly.compile(readFileSync('utility.wasm'));
async function bind(block) {
  const slots = JSON.parse(readFileSync(block+'.json'));
  const roles = Object.fromEntries(slots.map((name,i) => ['role'+i, xs => [...xs,name]]));
  return (await WebAssembly.instantiate(code,{roles})).exports.KotoApply;
}
const start = await bind('stem'), lap = await bind('period');
assert.deepEqual(lap(lap(start([]))), ['score','award','award','poll','notify','notify','poll','notify','notify']);
`)
	run(t, dir, "node", "blocks.mjs")
}

func testOmittedImports(t *testing.T, root, dir string, source []byte) {
	t.Helper()
	fixture, err := filepath.Abs(filepath.Join("testdata", "identity-imports.mjs"))
	if err != nil {
		t.Fatal(err)
	}
	run(t, dir, "node", fixture)
	reader, err := filepath.Abs("wasm.lean")
	if err != nil {
		t.Fatal(err)
	}
	args := []string{"env", "lean", "-DwarningAsError=true", "--run", reader}
	for _, file := range []string{"omitted", "explicit", "metadata-only", "missing-vector", "duplicate", "late", "self-call"} {
		args = append(args, filepath.Join(dir, file+".wasm"))
	}
	want := "[0,[]]\n[0,[]]\n[0,[]]\nnull\nnull\nnull\nnull"
	if got := strings.TrimSpace(run(t, root, "lake", args...)); got != want {
		t.Fatalf("import section decoding %q, want %q", got, want)
	}

	modulePath := filepath.Join(dir, "omitted.wasm")
	module, err := os.ReadFile(modulePath)
	if err != nil {
		t.Fatal(err)
	}
	cert, err := lang.UtilityBindingCertificate(source, module, 3, "")
	if err != nil {
		t.Fatal(err)
	}
	write(t, dir, "IdentityBinding.lean", cert)
	write(t, dir, "identity.kir", string(source))
	table := filepath.Join(dir, "table.json")
	args = []string{"env", "lean", "-DwarningAsError=true", "--run", filepath.Join(dir, "IdentityBinding.lean"),
		filepath.Join(dir, "identity.kir"), modulePath, table}
	run(t, root, "lake", args...)
	if got, err := os.ReadFile(table); err != nil || string(got) != "[]\n" {
		t.Fatalf("identity bindings %q, want []: %v", got, err)
	}
	args[6] = filepath.Join(dir, "explicit.wasm")
	args[7] = filepath.Join(dir, "rejected.json")
	rejectBinding(t, root, args, "module bytes differ from the certificate")
}

func checkWasmCalls(t *testing.T, root, dir string, hasRoles bool) {
	t.Helper()
	reader, err := filepath.Abs("wasm.lean")
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(dir, "utility.wasm")
	args := []string{"env", "lean", "-DwarningAsError=true", "--run", reader, path}
	want := "[0,[]]"
	if hasRoles {
		original, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		// The first two calls exchange positions. Both programs have the
		// same function type and still pass native WebAssembly validation.
		suffix := []byte{0x10, 0, 0x10, 1, 0x10, 1, 0x0b}
		if !bytes.HasSuffix(original, suffix) || bytes.Count(original, []byte("role1")) != 1 {
			t.Fatal("fixture no longer exposes the two independent changes")
		}
		swapped := bytes.Clone(original)
		first := len(swapped) - len(suffix) + 1
		swapped[first], swapped[first+2] = swapped[first+2], swapped[first]
		renamed := bytes.Replace(original, []byte("role1"), []byte("role9"), 1)
		for _, file := range []struct {
			name string
			data []byte
		}{{"swapped.wasm", swapped}, {"renamed.wasm", renamed}} {
			target := filepath.Join(dir, file.name)
			if err := os.WriteFile(target, file.data, 0600); err != nil {
				t.Fatal(err)
			}
			args = append(args, target)
		}
		write(t, dir, "changed.mjs", `import {readFileSync} from 'node:fs';
const one = x => x*10+1, two = x => x*10+2;
for (const [file, expected] of [['swapped.wasm',212],['renamed.wasm',122]]) {
  const {instance} = await WebAssembly.instantiate(readFileSync(file),{roles:{role0:one,role1:two,role9:two}});
  if (instance.exports.KotoApply(0) !== expected) throw Error(file);
}
`)
		run(t, dir, "node", "changed.mjs")
		fixtures, err := filepath.Abs(filepath.Join("testdata", "utility-modules.mjs"))
		if err != nil {
			t.Fatal(err)
		}
		run(t, dir, "node", fixtures)
		outputs := []string{"[2,[0,1,1]]", "[2,[1,0,1]]", "null"}
		for _, file := range []string{"debug.wasm", "padded.wasm", "annotated.wasm"} {
			args = append(args, filepath.Join(dir, file))
			outputs = append(outputs, "[2,[0,1,1]]")
		}
		for _, file := range []string{"bad-name.wasm", "truncated-name.wasm", "long-count.wasm", "extra-memory.wasm"} {
			args = append(args, filepath.Join(dir, file))
			outputs = append(outputs, "null")
		}
		testStaticBindings(t, root, dir, original, first)
		want = strings.Join(outputs, "\n")
	}
	if got := strings.TrimSpace(run(t, root, "lake", args...)); got != want {
		t.Fatalf("decoded WebAssembly calls %q, want %q", got, want)
	}
}

func testStaticBindings(t *testing.T, root, dir string, original []byte, first int) {
	t.Helper()
	// One source role is invoked three times. Its empty name is a valid
	// binding. An unused module import appears as JSON null.
	const source = `["koto/roles/1",[""],["app",1,["app",1,["app",1,0]]]]`
	oneSlot := bytes.Clone(original)
	oneSlot[first+2], oneSlot[first+4] = 0, 0
	write(t, dir, "merged.kir", source)
	write(t, dir, "one-slot.wasm", string(oneSlot))
	write(t, dir, "bind.mjs", `import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const entries = JSON.parse(readFileSync(process.argv[3],'utf8'));
const roles = Object.fromEntries(entries.map((r,i) => ['role'+i,
  r === '' ? x => ({v:x.v*10+1}) : () => {throw Error('unused import called') }]));
const {instance} = await WebAssembly.instantiate(readFileSync(process.argv[2]),{roles});
assert.deepEqual(instance.exports.KotoApply({v:0}),{v:111});
`)
	for _, tc := range []struct {
		file string
		want string
	}{
		{"utility.wasm", `["",""]`},
		{"one-slot.wasm", `["",null]`},
		{"annotated.wasm", `["",""]`},
		{"debug.wasm", `["",""]`},
	} {
		module, err := os.ReadFile(filepath.Join(dir, tc.file))
		if err != nil {
			t.Fatal(err)
		}
		cert, err := lang.UtilityBindingCertificate([]byte(source), module, 8, "")
		if err != nil {
			t.Fatal(err)
		}
		write(t, dir, "Bindings.lean", cert)
		table := filepath.Join(dir, tc.file+".json")
		args := []string{"env", "lean", "-DwarningAsError=true", "--run", filepath.Join(dir, "Bindings.lean"),
			filepath.Join(dir, "merged.kir"), filepath.Join(dir, tc.file), table}
		run(t, root, "lake", args...)
		got, err := os.ReadFile(table)
		if err != nil || strings.TrimSpace(string(got)) != tc.want {
			t.Fatalf("%s bindings %q, want %s: %v", tc.file, got, tc.want, err)
		}
		run(t, dir, "node", "bind.mjs", tc.file, table)
	}
	// Removing just the debug section invalidates the captured file identity.
	args := []string{"env", "lean", "-DwarningAsError=true", "--run", filepath.Join(dir, "Bindings.lean"),
		filepath.Join(dir, "merged.kir"), filepath.Join(dir, "utility.wasm"), filepath.Join(dir, "bindings.json")}
	rejectBinding(t, root, args, "module bytes differ from the certificate")
	cert, err := lang.UtilityBindingCertificate([]byte(namedUtility), oneSlot, 8, "")
	if err != nil {
		t.Fatal(err)
	}
	write(t, dir, "Bindings.lean", cert)
	write(t, dir, "wanted.kir", namedUtility)
	args[5], args[6] = filepath.Join(dir, "wanted.kir"), filepath.Join(dir, "one-slot.wasm")
	rejectBinding(t, root, args, "does not admit a static binding")
}

func rejectBinding(t *testing.T, root string, args []string, message string) {
	t.Helper()
	cmd := exec.CommandContext(t.Context(), "lake", args...)
	cmd.Dir = root
	if out, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(out), message) {
		t.Fatalf("expected %q, got %v: %s", message, err, out)
	}
	if _, err := os.Stat(args[len(args)-1]); !os.IsNotExist(err) {
		t.Fatalf("rejected binding must leave the output absent, got %v", err)
	}
}

func probeUtility(t *testing.T, dir, ext string, hasRoles bool) {
	t.Helper()
	switch ext {
	case "go":
		body := `x := new(int)
	if KotoApply(x) != x { t.Fatal("identity changed the input") }`
		if hasRoles {
			body = `x := new(int)
	score := func(in *int) *int { y := *in*10+1; return &y }
	award := func(in *int) *int { y := *in*10+2; return &y }
	if out := KotoApply(x, score, award); out == x || *out != 122 || *x != 0 { t.Fatal("callback order or result") }
	marker := new(int)
	calls := 0
	defer func() { if recover() != marker || calls != 2 { t.Fatal("callback exit") } }()
	KotoApply(x, func(v *int) *int { calls++; return v }, func(*int) *int { calls++; panic(marker) })`
		}
		write(t, dir, "utility_test.go", "package endpoint\nimport \"testing\"\nfunc TestApply(t *testing.T) {\n"+body+"\n}\n")
		run(t, dir, "go", "test", "utility.go", "utility_test.go")
	case "hpp":
		body := `auto x = std::make_unique<int>(7);
	auto original = x.get();
	auto result = koto::KotoApply(std::move(x));
	return result.get() == original && *result == 7 ? 0 : 1;`
		if hasRoles {
			body = `using Score = std::uint8_t;
	auto increment = [](Score n) { return n + 1; };
	auto bonus = [](auto n) -> Score { return n == 0 ? 7 : n + 1; };
	for (int n = 0; n < 256; ++n) {
	    auto start = static_cast<Score>(n);
	    Score credited = increment(start);
	    if (koto::KotoApply(start, increment, bonus) != bonus(bonus(credited))) return 2;
	}

	struct Turn {
	    int number;
	    explicit Turn(int n) : number(n) {}
	    Turn(const Turn&) = delete;
	};
	auto advance = [](Turn&& turn) { return Turn(turn.number + 1); };
	if (koto::KotoApply(Turn(0), advance, advance).number != 3) return 3;

	using Token = std::unique_ptr<int>;
	int calls = 0;
	bool stop = false;
	auto score = [&](Token x) { ++calls; return std::make_unique<int>(*x * 10 + 1); };
	auto award = [&](Token x) { ++calls; if (stop) throw 9; return std::make_unique<int>(*x * 10 + 2); };
	auto result = koto::KotoApply(std::make_unique<int>(0), score, award);
	if (*result != 122 || calls != 3) return 1;
	stop = true; calls = 0;
	try { koto::KotoApply(std::make_unique<int>(0), score, award); }
	catch (int marker) { return marker == 9 && calls == 2 ? 0 : 1; }
	return 1;`
		}
		write(t, dir, "probe.cpp", "#include \"utility.hpp\"\n#include <cstdint>\n#include <memory>\nint main() {\n"+body+"\n}\n")
		binary := filepath.Join(dir, "probe")
		run(t, dir, "c++", "-std=c++17", "-Wall", "-Werror", "-o", binary, "probe.cpp")
		run(t, dir, binary)
	case "cs":
		body := `var x = new int[] { 7 }; return Object.ReferenceEquals(KotoUtility.KotoApply(x),x) ? 0 : 1;`
		if hasRoles {
			body = `var x = new int[] { 0 }; var marker = new Exception(); bool stop = false; int calls = 0;
	Func<int[],int[]> score = v => { ++calls; return new int[] { v[0]*10+1 }; };
	Func<int[],int[]> award = v => { ++calls; if (stop) throw marker; return new int[] { v[0]*10+2 }; };
	var result = KotoUtility.KotoApply(x,score,award);
	if (result[0] != 122 || Object.ReferenceEquals(result,x) || x[0] != 0 || calls != 3) return 1;
	stop = true; calls = 0;
	try { KotoUtility.KotoApply(x,score,award); }
	catch (Exception error) { return Object.ReferenceEquals(error,marker) && calls == 2 ? 0 : 1; }
	return 1;`
		}
		write(t, dir, "Probe.cs", "using System;\npublic class Probe { public static int Main() {\n"+body+"\n}}\n")
		runCSharp(t, dir)
	case "ts", "wasm":
		bind := "import { KotoApply } from './utility.ts';\n"
		roles := ""
		if hasRoles {
			roles = ", score, award"
		}
		bind += "const apply = x => KotoApply(x" + roles + ");\n"
		if ext == "wasm" {
			bind = `import {readFileSync} from 'node:fs';
const bytes = readFileSync(new URL('./utility.wasm',import.meta.url));
const {instance} = await WebAssembly.instantiate(bytes,{roles});
const apply = instance.exports.KotoApply;
`
		}
		host := "const roles = {};\n"
		body := "const x = {}; if (apply(x) !== x) throw Error('identity changed the input');\n"
		if hasRoles {
			host = `let calls = 0, stop = false;
const marker = {};
const score = x => { ++calls; return {v:x.v*10+1}; };
const award = x => { ++calls; if (stop) throw marker; return {v:x.v*10+2}; };
const roles = {role0:score,role1:award};
`
			body = `const x = {v:0}, result = apply(x);
if (result === x || result.v !== 122 || x.v !== 0 || calls !== 3) throw Error('callback order or result');
stop = true; calls = 0;
let caught;
try { apply(x); } catch (e) { caught = e; }
if (caught !== marker || calls !== 2) throw Error('callback exit');
`
		}
		write(t, dir, "probe.mjs", host+bind+body)
		run(t, dir, "node", "probe.mjs")
	default:
		t.Fatalf("unknown utility target %q", ext)
	}
}
