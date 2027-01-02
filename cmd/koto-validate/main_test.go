// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/verify"
)

func validatorBinary(t *testing.T) string {
	t.Helper()
	binary := filepath.Join(t.TempDir(), "koto-validate")
	cmd := exec.CommandContext(t.Context(), "go", "build", "-buildvcs=false", "-o", binary, ".")
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build validator: %v\n%s", err, output)
	}
	return binary
}

func TestUsageWithoutToolchains(t *testing.T) {
	binary := validatorBinary(t)
	root := t.TempDir()
	stage := t.TempDir()
	t.Setenv("PATH", t.TempDir())
	t.Setenv("TMPDIR", stage)
	missing := filepath.Join(root, "missing")
	for _, args := range [][]string{{"-h"}, {"--help"}, {"-root", missing, "-h"}} {
		cmd := exec.CommandContext(t.Context(), binary, args...)
		cmd.Dir = root
		var out, diagnostic bytes.Buffer
		cmd.Stdout, cmd.Stderr = &out, &diagnostic
		if err := cmd.Run(); err != nil || diagnostic.Len() != 0 || !strings.Contains(out.String(), "Usage: koto-validate") || !strings.Contains(out.String(), "-static") || !strings.Contains(out.String(), "-proofs") {
			t.Fatalf("help %v: %v\nstdout: %s\nstderr: %s", args, err, &out, &diagnostic)
		}
	}
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"-unknown"}, "run 'koto-validate -h'"},
		{[]string{"-root"}, "flag needs an argument"},
		{[]string{"-timeout", "invalid"}, "invalid value"},
		{[]string{"-lobby=unknown"}, "expected pipe, tcp, sess"},
		{[]string{"-static", "-lobby"}, "select different checks"},
		{[]string{"-static", "-lobby=sess"}, "select different checks"},
		{[]string{"-proofs", "-static"}, "select different checks"},
		{[]string{"-proofs", "-lobby"}, "select different checks"},
		{[]string{"-lobby=tcp", "-proofs"}, "select different checks"},
		{[]string{"-root", missing, "-timeout", "0"}, "timeout must be positive"},
		{[]string{"-root", missing, "-timeout", "-1s"}, "timeout must be positive"},
		{[]string{"-root", missing, "extra"}, "use -root"},
	} {
		cmd := exec.CommandContext(t.Context(), binary, tc.args...)
		cmd.Dir = root
		var out, diagnostic bytes.Buffer
		cmd.Stdout, cmd.Stderr = &out, &diagnostic
		err := cmd.Run()
		var exit *exec.ExitError
		if !errors.As(err, &exit) || exit.ExitCode() != 1 || out.Len() != 0 || !strings.Contains(diagnostic.String(), "koto-validate: ") || !strings.Contains(diagnostic.String(), tc.want) {
			t.Fatalf("arguments %v: %v\nstdout: %s\nstderr: %s", tc.args, err, &out, &diagnostic)
		}
	}
	for _, dir := range []string{root, stage} {
		entries, err := os.ReadDir(dir)
		if err != nil || len(entries) != 0 {
			t.Fatalf("help or rejected arguments wrote files: %v; %v", entries, err)
		}
	}
	for name, data := range map[string]string{
		"README.md": "# Example\n", "source.go": "package example\n", "source.koto": "session none;\nreturn ();\n",
	} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.CommandContext(t.Context(), binary, "-static", "-lobby=false", "-root", root)
	cmd.Dir = stage
	var out, diagnostic bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &diagnostic
	if err := cmd.Run(); err != nil || diagnostic.Len() != 0 || !strings.Contains(out.String(), "PASS static: 1 Go and 1 Koto files formatted") {
		t.Fatalf("static without tools: %v\nstdout: %s\nstderr: %s", err, &out, &diagnostic)
	}

	readOnly, err := os.Open(os.DevNull)
	if err != nil {
		t.Fatal(err)
	}
	defer readOnly.Close()
	for _, arg := range []string{"-h", "-static"} {
		cmd := exec.CommandContext(t.Context(), binary, arg)
		var stderr bytes.Buffer
		cmd.Dir, cmd.Stdout, cmd.Stderr = root, readOnly, &stderr
		err := cmd.Run()
		var exit *exec.ExitError
		if !errors.As(err, &exit) || exit.ExitCode() != 1 || !strings.Contains(stderr.String(), "koto-validate: write ") {
			t.Fatalf("%s: expected a write error, got %v, stderr %q", arg, err, stderr.String())
		}
	}
}

const exampleDoctor = `package main

import "fmt"

func main() {
	fmt.Println("{\"lean_toolchain\":\"selected\",\"proof_inputs_sha256\":\"current\"}")
}
`

func TestModuleIdentity(t *testing.T) {
	binary := validatorBinary(t)
	for _, tc := range []struct{ name, module, want string }{
		{"canonical", "module code.hybscloud.com/koto\ngo 1.27\n", "undefined: moduleCheckReached"},
		{"header", "// Module comment.\nmodule code.hybscloud.com/koto\ngo 1.27\n", "undefined: moduleCheckReached"},
		{"directive order", "go 1.27\nmodule code.hybscloud.com/koto\n", "undefined: moduleCheckReached"},
		{"quoted path", "module \"code.hybscloud.com/koto\"\ngo 1.27\n", "undefined: moduleCheckReached"},
		{"wrong module", "module test.local/other\ngo 1.27\n", "must name a Koto source distribution"},
		{"missing module", "go 1.27\n", "must name a Koto source distribution"},
		{"malformed", "module code.hybscloud.com/koto\ninvalid directive\n", "unknown directive"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			files := map[string]string{
				"go.mod":           tc.module,
				"README.md":        "# Example\n[Source](source.go)\n",
				"cmd/koto/main.go": exampleDoctor,
				// With no stale examples, vet must still catch a type error.
				"source.go": "package example\n\nvar _ = moduleCheckReached\n",
			}
			if err := os.MkdirAll(filepath.Join(root, "cmd/koto"), 0700); err != nil {
				t.Fatal(err)
			}
			for name, contents := range files {
				if err := os.WriteFile(filepath.Join(root, name), []byte(contents), 0600); err != nil {
					t.Fatal(err)
				}
			}
			cmd := exec.CommandContext(t.Context(), binary, "-root", root)
			output, err := cmd.CombinedOutput()
			if err == nil || !strings.Contains(string(output), tc.want) {
				t.Fatalf("expected %q: %v\n%s", tc.want, err, output)
			}
			for name, contents := range files {
				data, err := os.ReadFile(filepath.Join(root, name))
				if err != nil || string(data) != contents {
					t.Fatalf("acceptance changed %s: %v", name, err)
				}
			}
		})
	}
}

func TestNestedTemporaryDirectory(t *testing.T) {
	binary := validatorBinary(t)
	root := t.TempDir()
	for name, contents := range map[string]string{
		"go.mod":    "module code.hybscloud.com/koto\ngo 1.27\n",
		"README.md": "# Example\n",
	} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	temporary := filepath.Join(root, "tmp")
	if err := os.Mkdir(temporary, 0700); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), binary, "-root", root)
	cmd.Env = append(os.Environ(), "TMPDIR="+temporary)
	output, err := cmd.CombinedOutput()
	if err == nil || !strings.Contains(string(output), "outside source") {
		t.Fatalf("nested temporary directory was not rejected: %v\n%s", err, output)
	}
	entries, err := os.ReadDir(temporary)
	if err != nil || len(entries) != 0 {
		t.Fatalf("stage not cleaned up: %v; %v", entries, err)
	}
}

func savedExampleDistribution(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	// The selected distribution has its own compiler and proof library.
	// Match the target reader's handling of case variants in the record.
	const source = "session none;\nreturn ();\n"
	const binding = "{}\n"
	const host = `package example

import "embed"

//go:embed assets host.go
var Rooms embed.FS
`
	const asset = "gate\n"
	const target = "package example\n\nvar _ = Rooms\n"
	const certificate = "import Proof\n"
	digest := func(s string) string { return verify.Digest([]byte(s)) }
	record := map[string]any{
		"format":         "koto/F_seq/1",
		"source_sha256":  digest(source),
		"binding_sha256": digest(binding),
		"target_sha256":  digest(target),
		"Proof": map[string]string{
			"toolchain":          "selected",
			"Inputs_SHA256":      "current",
			"certificate_sha256": digest(certificate),
		},
	}
	files := map[string]string{
		"go.mod":           "module code.hybscloud.com/koto\ngo 1.27\n",
		"README.md":        "# Example\n",
		"cmd/koto/main.go": exampleDoctor,
	}
	for _, stem := range []string{
		"compiler/exchange", "branching/echo", "framed/gate/gate", "framed/send",
		"lobby/away/role", "lobby/ready/role", "lobby/referee/role", "lobby/table/role",
	} {
		base := "examples/" + stem
		files[base+".koto"] = source
		files[path.Dir(base)+"/host.json"] = binding
		if stem == "compiler/exchange" {
			base += "/exchange"
		}
		dir := path.Dir(base)
		typing := gogen.HostEvidence{
			Package:  "code.hybscloud.com/koto/" + dir,
			GOOS:     runtime.GOOS,
			GOARCH:   runtime.GOARCH,
			Sources:  map[string]string{"host.go": digest(host)},
			Embedded: map[string]string{"host.go": digest(host), "assets/room.txt": digest(asset)},
		}
		if stem == "lobby/ready/role" {
			typing.GOARCH = "other-arch"
		}
		if stem == "framed/gate/gate" {
			// Only this host embeds its compact JSON record. The other
			// examples can use the same encoding without changing Go inputs.
			const maps = `package example

import _ "embed"

//go:embed gate_koto.go.json
var Report []byte
`
			typing.Sources["maps.go"] = digest(maps)
			typing.EmbeddedOutputs = map[string]string{"gate_koto.go.json": "report"}
			files[dir+"/maps.go"] = maps
		}
		record["host_typing"] = typing
		data, err := json.Marshal(record)
		if err != nil {
			t.Fatal(err)
		}
		files[dir+"/host.go"] = host
		files[dir+"/assets/room.txt"] = asset
		files[base+"_koto.go"] = target
		files[base+"_koto.go.proof.lean"] = certificate
		files[base+"_koto.go.json"] = string(data)
	}
	const echo = "examples/branching/echo_koto.go.json"
	const away = "examples/lobby/away/role_koto.go.json"
	files[echo] = strings.Replace(files[echo], "current", "old", 1)
	files[away] = strings.Replace(files[away], "selected", "other", 1)
	files["examples/framed/go.mod"] = "module example.com/moved\ngo 1.27\n"
	// Neither addition changes a digest in the gate's record. Go selects
	// both, but excludes the extra files in the exchange package.
	files["examples/framed/gate/extra.go"] = "package example\n"
	files["examples/framed/gate/assets/second.txt"] = "tower\n"
	files["examples/compiler/exchange/extra_test.go"] = "package example\n"
	files["examples/compiler/exchange/ignored.go"] = "//go:build ignore\n\npackage example\n"
	files["examples/compiler/exchange/assets/.hidden"] = "hidden\n"
	files["examples/framed/send.koto"] = "session none;\nreturn true;\n"
	files["examples/framed/assets/room.txt"] = "square\n"
	files["examples/lobby/ready/host.json"] = "{ }\n"
	files["examples/lobby/referee/role_koto.go"] += "\nconst Changed = true\n"
	files["examples/lobby/table/role_koto.go.proof.lean"] += "-- edited\n"
	for name, contents := range files {
		path := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

func TestSavedProofInputs(t *testing.T) {
	binary := validatorBinary(t)
	root := savedExampleDistribution(t)
	check := func(want, absent []string) {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), binary, "-root", root)
		out, err := cmd.CombinedOutput()
		if err == nil || bytes.Contains(out, []byte("RUN go test")) {
			t.Fatalf("expected rejection before race tests: %v\n%s", err, out)
		}
		for _, text := range want {
			if !bytes.Contains(out, []byte(text)) {
				t.Errorf("missing %q in %s", text, out)
			}
		}
		for _, text := range absent {
			if bytes.Contains(out, []byte(text)) {
				t.Errorf("unexpected %q in %s", text, out)
			}
		}
	}
	check([]string{
		"branching/echo_koto.go.json (proof inputs changed)",
		"gate_koto.go.json (embedded compilation report differs from its canonical bytes",
		"Go package changed from code.hybscloud.com/koto/examples/framed/gate to example.com/moved/gate",
		"examples/framed/gate/extra.go added to Go sources",
		"examples/framed/gate/assets/second.txt added to embedded files",
		"-host examples/framed/gate examples/framed/gate/gate.koto",
		"lobby/away/role_koto.go.json (Lean toolchain changed)",
		"examples/framed/send.koto changed",
		"examples/framed/assets/room.txt changed",
		"examples/lobby/ready/host.json changed",
		"saved Go target " + runtime.GOOS + "/other-arch differs from current target " + runtime.GOOS + "/" + runtime.GOARCH,
		"Check GOOS and GOARCH before recompiling",
		"examples/lobby/referee/role_koto.go changed",
		"examples/lobby/table/role_koto.go.proof.lean changed",
		"GOWORK=off go run ./cmd/koto compile -binding examples/branching/host.json -host examples/branching examples/branching/echo.koto",
	}, []string{"exchange_koto.go.json", "-o ", "-host examples/lobby/referee", "-host examples/lobby/table", "-host examples/lobby/ready"})

	// Rename a Go input and split an embedded map into tiles. The old
	// asset path is now a directory. The generated gate and proof are intact.
	gateDir := filepath.Join(root, "examples/framed/gate")
	if err := os.Rename(filepath.Join(gateDir, "maps.go"), filepath.Join(gateDir, "terrain.go")); err != nil {
		t.Fatal(err)
	}
	asset := filepath.Join(gateDir, "assets/room.txt")
	if err := os.Remove(asset); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(asset, 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(asset, "tile"), []byte("gate\n"), 0600); err != nil {
		t.Fatal(err)
	}
	// The embedded name still matches if the record calls the report
	// a Go target. That must not bypass the check on embedded outputs.
	gate := filepath.Join(gateDir, "gate_koto.go.json")
	data, err := os.ReadFile(gate)
	if err != nil {
		t.Fatal(err)
	}
	data = bytes.Replace(data, []byte(`"report"`), []byte(`"target"`), 1)
	if err := os.WriteFile(gate, data, 0600); err != nil {
		t.Fatal(err)
	}
	// Removing Rooms leaves the saved exchange referring to an undefined
	// name. The validator should still show the command to regenerate it.
	host := filepath.Join(root, "examples/compiler/exchange/host.go")
	if err := os.WriteFile(host, []byte("package example\n\nconst Open = false\n"), 0600); err != nil {
		t.Fatal(err)
	}
	for _, file := range []string{
		"examples/framed/send_koto.go.json",
		"examples/lobby/ready/role_koto.go.proof.lean",
		"examples/lobby/away/host.go",
		"examples/lobby/table/role_koto.go",
		"examples/lobby/table/role_koto.go.proof.lean",
		"examples/lobby/table/role_koto.go.json",
	} {
		if err := os.Remove(filepath.Join(root, file)); err != nil {
			t.Fatal(err)
		}
	}
	check([]string{
		"examples/compiler/exchange/host.go changed",
		"examples/compiler/exchange/host.go removed from embedded files",
		"examples/compiler/exchange/assets/room.txt removed from embedded files",
		"-binding examples/compiler/host.json -host examples/compiler/exchange examples/compiler/exchange.koto",
		"examples/framed/gate/maps.go removed from Go sources",
		"examples/framed/gate/terrain.go added to Go sources",
		"examples/framed/gate/assets/room.txt removed from embedded files",
		"examples/framed/gate/assets/room.txt/tile added to embedded files",
		`embedded file gate_koto.go.json does not match output "target"`,
		"-host examples/framed/gate examples/framed/gate/gate.koto",
		"send_koto.go.json is missing",
		"role_koto.go.proof.lean missing",
		"examples/lobby/away/host.go missing",
		"examples/lobby/table/role_koto.go.json is missing",
	}, []string{"-o ", "-host examples/framed ", "-host examples/lobby/ready ", "-host examples/lobby/away ", "-host examples/lobby/table "})

	// A default rebuild reads the entire record before touching its outputs.
	// One broken record must not hide problems in the other packages.
	data = bytes.Replace(data, []byte(`"host_typing":{`), []byte(`"host_typing":{"comment":"review",`), 1)
	if err := os.WriteFile(gate, data, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(root, "examples/lobby/ready/role_koto.go.json"), []byte("{"), 0600); err != nil {
		t.Fatal(err)
	}
	// The away role now supplies its missing host in the Koto source.
	const inline = "session none;\nreturn ();\n\ngo {\n  type Host struct{}\n}\n"
	if err := os.WriteFile(filepath.Join(root, "examples/lobby/away/role.koto"), []byte(inline), 0600); err != nil {
		t.Fatal(err)
	}
	check([]string{
		"branching/echo_koto.go.json (proof inputs changed)",
		`read examples/framed/gate/gate_koto.go.json: unknown field at "/host_typing/comment"`,
		"read examples/lobby/ready/role_koto.go.json",
		"-host examples/lobby/away examples/lobby/away/role.koto",
		"examples/lobby/table/role_koto.go.json is missing",
	}, []string{"-host examples/framed/gate ", "-host examples/lobby/ready "})

	// A proof replay can run before regenerating the Go records. It must
	// still check the selected distribution's examples before starting Lake.
	checkReplay := func(want string) {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), binary, "-proofs", "-root", root, "-lobby=false")
		out, err := cmd.CombinedOutput()
		if err == nil || !bytes.Contains(out, []byte(want)) || bytes.Contains(out, []byte("RUN lake")) ||
			bytes.Contains(out, []byte("RUN go vet")) || bytes.Contains(out, []byte("RUN go test")) {
			t.Fatalf("expected %q before building: %v\n%s", want, err, out)
		}
	}
	checkReplay("required proof example examples/suspension.lean")
	if err := os.WriteFile(filepath.Join(root, "examples/suspension.lean"), nil, 0600); err != nil {
		t.Fatal(err)
	}
	checkReplay("required proof example examples/entry.lean")
}

func TestProofInventory(t *testing.T) {
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	pin, err := os.ReadFile("../../lean-toolchain")
	if err != nil {
		t.Fatal(err)
	}
	inventory, err := filepath.Abs("Inventory.lean")
	if err != nil {
		t.Fatal(err)
	}
	// Keep the imported environment fixed while the source inventory changes.
	t.Chdir(t.TempDir())
	t.Setenv("LEAN_PATH", ".")
	for _, dir := range []string{"Proof", "examples"} {
		if err := os.Mkdir(dir, 0700); err != nil {
			t.Fatal(err)
		}
	}
	lean := func(wantErr string, args ...string) string {
		t.Helper()
		args = append([]string{"run", strings.TrimSpace(string(pin)), "lean", "-DwarningAsError=true"}, args...)
		out, err := exec.CommandContext(t.Context(), "elan", args...).CombinedOutput()
		if (err != nil) != (wantErr != "") || !bytes.Contains(out, []byte(wantErr)) {
			t.Fatalf("elan %v: %v, want %q\n%s", args, err, wantErr, out)
		}
		return strings.TrimSpace(string(out))
	}
	write := func(name, contents string) {
		t.Helper()
		if err := os.WriteFile(name+".lean", []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, module := range []struct{ name, dependency string }{
		{"Proof/Leaf", "Lean.Elab.BuiltinCommand"}, {"Proof", "Proof.Leaf"}, {"Proof/Audit", "Proof"},
	} {
		write(module.name, "import "+module.dependency+"\n")
		lean("", "-o", module.name+".olean", module.name+".lean")
	}
	write("examples/A", "/- import Other -/\nimport Z\n")
	write("examples/Z", "import Proof.Leaf\n")
	if got := lean("", inventory); got != `["Z","A"]` {
		t.Fatalf("wrong import order: %s", got)
	}
	write("examples/Z", "import A\n")
	lean("cyclic example imports", inventory)
	write("examples/Z", "")
	write("Proof/Detached", "")
	lean("Proof.Audit does not import "+filepath.Join("Proof", "Detached.lean"), inventory)
}

func TestSelectedDistribution(t *testing.T) {
	binary := validatorBinary(t)
	dir := t.TempDir()
	for _, name := range []string{"dist", "blue/sub", "blue/dist"} {
		if err := os.MkdirAll(filepath.Join(dir, name), 0700); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink("blue/sub", filepath.Join(dir, "active")); err != nil {
		t.Fatal(err)
	}
	for name, data := range map[string]string{"dist": "# Good\n", "blue/dist": "[Broken](missing.md)\n"} {
		if err := os.WriteFile(filepath.Join(dir, name, "README.md"), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, mode := range []string{"-static", "-static=false", "-proofs"} {
		cmd := exec.CommandContext(t.Context(), binary, mode, "-root", "active/../dist")
		cmd.Dir = dir
		if out, err := cmd.CombinedOutput(); err == nil || !bytes.Contains(out, []byte("broken link missing.md")) {
			t.Errorf("%s checked the wrong distribution: %v\n%s", mode, err, out)
		}
	}
}
