// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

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
				"go.mod":    tc.module,
				"README.md": "# Example\n[Source](source.go)\n",
				// A type error stops acceptance after module parsing and static checks.
				"source.go": "package example\n\nvar _ = moduleCheckReached\n",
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

func TestSavedProofInputs(t *testing.T) {
	binary := validatorBinary(t)
	root := t.TempDir()
	// The selected distribution has its own compiler and proof library.
	// The target reader accepts case variants and checks the other fields separately.
	const current = `{"format":"koto/F_seq/1","Proof":{"toolchain":"selected","Inputs_SHA256":"current"}}`
	const stale = `{"proof":{"toolchain":"selected","inputs_sha256":"old"}}`
	files := map[string]string{
		"go.mod":    "module code.hybscloud.com/koto\ngo 1.27\n",
		"README.md": "# Example\n",
		"cmd/koto/main.go": `package main

import "fmt"

func main() {
	fmt.Println("{\"lean_toolchain\":\"selected\",\"proof_inputs_sha256\":\"current\"}")
}
`,
		"examples/compiler/exchange/exchange_koto.go.json": current,
		"examples/branching/echo_koto.go.json":             stale,
		"examples/framed/gate/gate_koto.go.json":           stale,
		"examples/lobby/away/role_koto.go.json":            `{"proof":{"toolchain":"other","inputs_sha256":"current"}}`,
	}
	for name, contents := range files {
		path := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.CommandContext(t.Context(), binary, "-root", root)
	out, err := cmd.CombinedOutput()
	if err == nil || bytes.Contains(out, []byte("RUN go test")) || bytes.Contains(out, []byte("exchange_koto.go.json")) {
		t.Fatalf("expected rejection before race tests using the selected compiler: %v\n%s", err, out)
	}
	for _, name := range []string{
		"branching/echo_koto.go.json (proof inputs changed)",
		"framed/gate/gate_koto.go.json (proof inputs changed)",
		"lobby/away/role_koto.go.json (Lean toolchain changed)",
	} {
		if !bytes.Contains(out, []byte(name)) {
			t.Errorf("missing stale record %s in %s", name, out)
		}
	}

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
