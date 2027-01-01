// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/verify"
)

func TestResumeBlock(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	const root = "../../examples/lobby/referee/"
	const single, double = root + "single.kir", root + "double.kir"
	apply := func(input, reject string, args ...string) {
		t.Helper()
		cmd := proofCommand(t, binary, args...)
		cmd.Stdin = strings.NewReader(input)
		out, err := cmd.CombinedOutput()
		if reject == "" && err != nil || reject != "" && (err == nil || !strings.Contains(string(out), reject)) {
			t.Fatalf("koto %v: want rejection %q, got %v\n%s", args, reject, err, out)
		}
	}
	build := func(name, source, input string, flags ...string) string {
		t.Helper()
		path := filepath.Join(dir, name+".wasm")
		args := append([]string{"compile"}, flags...)
		apply(input, "", append(args, "-o", path, source)...)
		return path
	}
	checkTable := func(module, source, input, option, value, want, reject string) string {
		t.Helper()
		path := filepath.Join(t.TempDir(), "bindings.json")
		args := []string{"compile", "-block", "resume", "-bind", module, option, value, "-o", path, source}
		apply(input, reject, args...)
		got, err := os.ReadFile(path)
		if reject != "" {
			if !os.IsNotExist(err) {
				t.Fatalf("unexpected table after rejection: %q, %v", got, err)
			}
		} else if err != nil || strings.TrimSpace(string(got)) != want {
			t.Fatalf("%s %s: %s, %v, want %s", option, value, got, err, want)
		}
		return path
	}
	bind := func(module, source, input, phase, want, reject string) {
		t.Helper()
		checkTable(module, source, input, "-phase", phase, want, reject)
	}
	short := build("short", double, "", "-block", "resume")
	bind(short, double, "", "1", `["camera","score","camera"]`, "")
	bind(short, double, "", "3", "", "resume phase must be smaller")
	// Three distinct imports can spell the next three calls of a period
	// two schedule, but repeating them starts the next block out of phase.
	const conflict = "does not admit a static binding"
	bind(short, single, "", "0", "", conflict)

	// A preexisting module can serve phase zero but its first two calls
	// share a slot. The two other rotations each need different names there.
	const fixed = `["koto/roles/1",["camera","camera","score"],["app",3,["app",2,["app",1,0]]]]`
	flat := build("flat", "-", fixed)
	bind(flat, double, "", "0", `["camera","score"]`, "")
	for _, phase := range []string{"1", "2"} {
		bind(flat, double, "", phase, "", conflict)
	}

	const silent = `["koto/roles/1",[],["app",["app",["rec",["arr",0,0],["arr",0,0],["lam",0,["app",["app",2,["lam",0,["app",2,0]]],["app",1,0]]]],["lam",0,0]],0]]`
	empty := build("silent", "-", silent, "-block", "resume")
	bind(empty, "-", silent, "0", "[]", "")
	bind(empty, double, "", "0", "", conflict)
	apply("", "noncommuting plan", "compile", "-block", "resume", "-o", filepath.Join(dir, "bad.go"), root+"growing.kir")

	shared := build("shared", double, "", "-block", "resume", "-from", single)
	apply("", "", "check", "-block", "resume", "-from", single, "-target", shared, double)
	bind(shared, single, "", "1", `["score","camera","score","camera","score","camera"]`, "")
	bind(shared, double, "", "2", `["score","camera","camera","score","camera","camera"]`, "")

	// Returning through inspection adds no calls to the common layout.
	policy := build("policy", single, "", "-block", "resume", "-routes", root+"routes.json")
	original, err := os.ReadFile(shared)
	if err != nil {
		t.Fatal(err)
	}
	block, err := os.ReadFile(policy)
	if err != nil || !bytes.Equal(original, block) {
		t.Fatalf("different layout for the same rotations: %v", err)
	}
	// Reuse import zero instead of five in the final call. This still
	// encodes a valid module, but camera and score now share a slot.
	if !bytes.HasSuffix(block, []byte{0x10, 5, 0x0b}) {
		t.Fatal("expected a final call to role5")
	}
	block[len(block)-2] = 0
	alias := filepath.Join(dir, "alias.wasm")
	if err := os.WriteFile(alias, block, 0600); err != nil {
		t.Fatal(err)
	}
	bind(alias, single, "", "0", "", conflict)

	install := func(module, src, input, routes, want, reject string) string {
		t.Helper()
		return checkTable(module, src, input, "-routes", routes, want, reject)
	}
	const local = `["koto/routes/1",0,[[null,[]]]]`
	one := filepath.Join(dir, "one.json")
	if err := os.WriteFile(one, []byte(local), 0600); err != nil {
		t.Fatal(err)
	}
	install(empty, "-", silent, one, `{"calls":0,"divisor":0,"entry":0,"format":"koto/installation/1","offsets":[],"sites":[{"next":[],"retain":1,"roles":[]}]}`, "")
	install(empty, double, "", one, "", "must be empty")
	install(policy, root+"growing.kir", "", one, "", "cannot serve every reachable phase")
	// Phase zero succeeds for flat above. The other phases rule it out.
	install(flat, double, "", one, "", "cannot serve every reachable phase")

	// Reusing a module after the last fork requires only three phases.
	const downstream = `["koto/routes/1",2,[[null,[1]],[null,[]],[["camera","camera","score","camera","camera","score"],[3]],[["inspect","inspect","inspect","inspect","inspect","inspect"],[]]]]`
	const plan = `{"calls":6,"divisor":3,"entry":2,"format":"koto/installation/1","offsets":[1,null,null,2,null,0],"sites":[null,null,{"next":[3],"retain":3,"roles":["camera","camera","score"]},{"next":[],"retain":1,"roles":["inspect"]}]}`
	three := filepath.Join(dir, "three.wasm")
	module := bytes.Clone(original)
	for i, slot := range []byte{5, 0, 3, 5, 0, 3} {
		pos := len(module) - 12 + 2*i
		if module[pos-1] != 0x10 || int(module[pos]) != i {
			t.Fatalf("expected call to import %d", i)
		}
		module[pos] = slot
	}
	if err := os.WriteFile(three, module, 0600); err != nil {
		t.Fatal(err)
	}
	install(three, single, "", root+"routes.json", "", "cannot serve every reachable phase")
	path := install(three, single, downstream, "-", plan, "")
	apply(downstream, "", "check", "-block", "resume", "-routes", "-", "-bind", three, "-target", path, single)
	proof, err := os.ReadFile(path + ".proof.lean")
	if err != nil {
		t.Fatal(err)
	}
	src, err := os.ReadFile(single)
	if err != nil {
		t.Fatal(err)
	}
	for i, message := range []string{"source bytes differ", "source bytes differ", "module bytes differ"} {
		inputs := [3][]byte{src, []byte(downstream), module}
		inputs[i] = append(bytes.Clone(inputs[i]), ' ')
		if _, err := verify.RenderRouteBindings(t.Context(), string(proof), inputs[0], inputs[1], inputs[2]); err == nil || !strings.Contains(err.Error(), message) {
			t.Fatalf("replaying with changed input %d: %v", i, err)
		}
	}
}

func TestRouteRetention(t *testing.T) {
	binary := cliBinary(t)
	path, err := filepath.Abs("../../examples/lobby/referee/growing.kir")
	if err != nil {
		t.Fatal(err)
	}
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ policy, reason string }{
		{`["koto/routes/1",0,[]]`, "at least one site"},
		{`["koto/routes/1",1,[[null,[]]]]`, "entry: expected a site index"},
		{`["koto/routes/1",0,[[null,[1]]]]`, "site 0: expected a site index"},
		{`["koto/routes/1",0,[[null,[]],[["inspect"],[]]]]`, "same number of role positions"},
	} {
		checkSchedule(t, binary, tc.policy, "", tc.reason, "-growth", "-routes", "-", path)
	}

	// Even a one-name desk needs the full count if it can hand off to
	// a nonperiodic referee. An isolated desk can use one fixed slot.
	const policy = `["koto/routes/1",0,[[["inspect","inspect"],[1]],[null,[]],[["inspect","inspect"],[]]]]`
	const want = `{"entry":0,"format":"koto/retention/1","sites":[{"finish":["inspect"],"increment":["inspect"],"next":[1],"reports":1,"retain":null},{"finish":["score"],"increment":["camera"],"next":[],"reports":null,"retain":null},{"finish":["inspect"],"increment":["inspect"],"next":[],"reports":1,"retain":1}]}`
	proof := checkSchedule(t, binary, policy, want, "", "-growth", "-routes", "-", path)
	for _, pair := range [][2]string{{string(src) + " ", policy}, {string(src), policy + " "}} {
		_, err := verify.RenderRelocationTable(t.Context(), proof, []byte(pair[0]), []byte(pair[1]))
		if err == nil || !strings.Contains(err.Error(), "source bytes differ") {
			t.Fatalf("replaying with changed input: %v", err)
		}
	}
	isolated := strings.Replace(policy, ",0,", ",2,", 1)
	for _, routes := range []string{policy, isolated} {
		module := filepath.Join(t.TempDir(), "review.go")
		cmd := proofCommand(t, binary, "compile", "-block", "resume", "-routes", "-", "-o", module, path)
		cmd.Stdin = strings.NewReader(routes)
		out, err := cmd.CombinedOutput()
		if routes == policy {
			if err == nil || !strings.Contains(string(out), "requires the exact reply count") {
				t.Fatalf("unbounded destination: %v\n%s", err, out)
			}
			if _, err := os.Stat(module); !os.IsNotExist(err) {
				t.Fatalf("unexpected module after rejection: %v", err)
			}
			continue
		}
		if err != nil {
			t.Fatalf("isolated desk: %v\n%s", err, out)
		}
		block, err := os.ReadFile(module)
		if err != nil || strings.Count(string(block), "value = role") != 1 {
			t.Fatalf("expected one call at the isolated desk: %v\n%s", err, block)
		}
	}
}

func TestRouteTransfer(t *testing.T) {
	binary := cliBinary(t)
	dir, err := filepath.Abs("../../examples/lobby/referee")
	if err != nil {
		t.Fatal(err)
	}
	source := filepath.Join(dir, "single.kir")
	policy := filepath.Join(dir, "routes.json")
	next := filepath.Join(dir, "return.json")
	// The reverse direction must distinguish three laps of each
	// two-phase rank if the desk may lead back to either referee.
	checkSchedule(t, binary, "", `{"format":"koto/transfer/1","from":0,"required":6,"sites":[{"additional":3,"prepared":6,"retain":2}],"to":0}`,
		"", "-growth", "-from-routes", next, "-routes", policy, source)
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	want := read(filepath.Join(dir, "resume", "transfer.json"))
	proof := checkSchedule(t, binary, string(read(next)), strings.TrimSpace(string(want)), "",
		"-growth", "-from-routes", policy, "-routes", "-", source)
	for i := range 3 {
		data := [3][]byte{read(source), read(policy), read(next)}
		data[i] = append(data[i], ' ')
		_, err := verify.RenderRouteTransfer(t.Context(), proof, data[0], data[1], data[2])
		if err == nil || !strings.Contains(err.Error(), "source bytes differ") {
			t.Fatalf("changed transfer input %d: %v", i, err)
		}
	}
	// Only the first two sites are reachable. An exact count can always
	// be projected, but a finite observation cannot recover it.
	const old = `["koto/routes/1",0,[[null,[1]],[["desk","desk"],[]],[null,[]]]]`
	const exact = `{"format":"koto/transfer/1","from":0,"required":null,"sites":[{"additional":1,"prepared":null,"retain":null},{"additional":null,"prepared":null,"retain":1},null],"to":0}`
	checkSchedule(t, binary, old, exact, "", "-growth", "-from-routes", "-", "-routes", next, filepath.Join(dir, "growing.kir"))
	checkSchedule(t, binary, `["koto/routes/1",0,[[["desk"],[]]]]`, "", "same number of role positions",
		"-growth", "-from-routes", "-", "-routes", next, source)
}
