// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func cliBinary(t *testing.T) string {
	t.Helper()
	selector, err := fs.ReadFile(koto.ProofFiles(), "lean-toolchain")
	if err != nil {
		t.Fatal(err)
	}
	installed, err := exec.CommandContext(t.Context(), "elan", "toolchain", "list").Output()
	found := false
	for line := range strings.SplitSeq(string(installed), "\n") {
		fields := strings.Fields(line)
		if len(fields) > 0 && fields[0] == strings.TrimSpace(string(selector)) {
			found = true
		}
	}
	if err != nil || !found {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal("pinned Lean toolchain is required")
		}
		t.Skip("pinned Lean toolchain unavailable")
	}
	return buildCLI(t)
}

func buildCLI(t *testing.T) string {
	t.Helper()
	t.Setenv("GOWORK", "off")
	binary := filepath.Join(t.TempDir(), "koto")
	cmd := exec.CommandContext(t.Context(), "go", "build", "-buildvcs=false", "-o", binary, ".")
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, output)
	}
	return binary
}

// A fresh proof build gets the remaining Go test budget, just as it does
// when the distribution validator invokes the CLI directly.
func proofCommand(t *testing.T, binary string, args ...string) *exec.Cmd {
	t.Helper()
	if deadline, ok := t.Deadline(); ok {
		remaining := time.Until(deadline)
		if remaining <= 0 {
			t.Fatal("test deadline expired before starting Koto")
		}
		args = slices.Concat([]string{args[0], "-timeout", remaining.String()}, args[1:])
	}
	return exec.CommandContext(t.Context(), binary, args...)
}

func TestProofCommandUsesTestDeadline(t *testing.T) {
	deadline, bounded := t.Deadline()
	before := time.Until(deadline)
	cmd := proofCommand(t, "koto", "check", "-json", "source.koto")
	if !bounded {
		if !slices.Equal(cmd.Args, []string{"koto", "check", "-json", "source.koto"}) {
			t.Fatal(cmd.Args)
		}
		return
	}
	if len(cmd.Args) != 6 || cmd.Args[2] != "-timeout" || !slices.Equal(cmd.Args[4:], []string{"-json", "source.koto"}) {
		t.Fatal(cmd.Args)
	}
	budget, err := time.ParseDuration(cmd.Args[3])
	if err != nil || budget < time.Until(deadline) || budget > before {
		t.Fatalf("timeout %q is outside the remaining test budget", cmd.Args[3])
	}
}

func TestVerifySavedArtifacts(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	// The package clause leaves the predeclared bool type in scope.
	files := map[string][]byte{
		"go.mod":      []byte("module test.local/verify\ngo 1.26.0\n"),
		"host.go":     []byte("package bool\nimport \"embed\"\n//go:embed *.json\nvar assets embed.FS\ntype Host struct{}\nfunc (*Host) SendBool(bool)(uint64,error){return 0,nil}\nfunc (*Host) close()(uint64,error){return 0,nil}\n"),
		"resume.json": []byte("[null,6]\n"),
		"source.koto": []byte("session !Bool.end; send true; close; return true;"),
		"host.json":   []byte(`{"package":"bool","machine":"Machine","host":"Host","methods":{"send.bool":"SendBool","close":"close"}}`),
	}
	write := func(name string, data []byte) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	for name, data := range files {
		write(name, data)
	}
	args := []string{"compile", "-binding", filepath.Join(dir, "host.json"), "-host", dir, "-o", filepath.Join(dir, "machine.go"), filepath.Join(dir, "source.koto")}
	cmd := proofCommand(t, binary, args...)
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile: %v\n%s", err, output)
	}
	for _, name := range []string{"machine.go", "machine.go.proof.lean", "machine.go.json"} {
		data, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			t.Fatal(err)
		}
		files[name] = data
	}
	args[0], args[5] = "verify", "-target"
	run := func(t *testing.T, want string) {
		t.Helper()
		before := make(map[string][]byte)
		for name := range files {
			data, err := os.ReadFile(filepath.Join(dir, name))
			if err != nil {
				t.Fatal(err)
			}
			before[name] = data
		}
		cmd := proofCommand(t, binary, args...)
		output, err := cmd.CombinedOutput()
		if want == "" {
			if err != nil || !strings.Contains(string(output), "verified ") {
				t.Fatalf("verify: %v\n%s", err, output)
			}
		} else if err == nil || !strings.Contains(string(output), want) {
			t.Fatalf("expected %q: %v\n%s", want, err, output)
		}
		for name, data := range before {
			after, err := os.ReadFile(filepath.Join(dir, name))
			if err != nil || !bytes.Equal(data, after) {
				t.Fatalf("verification changed %s", name)
			}
		}
	}
	run(t, "")
	t.Run("overlay removes the report from the embedded filesystem", func(t *testing.T) {
		overlay := filepath.Join(t.TempDir(), "overlay.json")
		data, err := json.Marshal(struct{ Replace map[string]string }{map[string]string{filepath.Join(dir, "machine.go.json"): ""}})
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(overlay, data, 0600); err != nil {
			t.Fatal(err)
		}
		t.Setenv("GOFLAGS", "-overlay="+overlay)
		run(t, "embedded host inputs changed")
	})
	editRecord := func(change func(map[string]any)) []byte {
		t.Helper()
		var record map[string]any
		if err := json.Unmarshal(files["machine.go.json"], &record); err != nil {
			t.Fatal(err)
		}
		change(record)
		data, err := json.Marshal(record)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	otherArch := "arm64"
	if runtime.GOARCH == otherArch {
		otherArch = "amd64"
	}
	for _, tc := range []struct {
		name, file, want string
		data             []byte
	}{
		{"source", "source.koto", "source changed", append(bytes.Clone(files["source.koto"]), []byte(" // edit\n")...)},
		{"binding", "host.json", "binding changed", append(bytes.Clone(files["host.json"]), '\n')},
		{"host", "host.go", "host inputs", append(bytes.Clone(files["host.go"]), []byte("// edit\n")...)},
		{"Go target", "machine.go.json", "saved Go target linux/" + otherArch + " differs from current target " + runtime.GOOS + "/" + runtime.GOARCH, editRecord(func(r map[string]any) {
			host := r["host_typing"].(map[string]any)
			host["goos"], host["goarch"] = "linux", otherArch
		})},
		{"changed resume address", "resume.json", "embedded host inputs changed", []byte("[null,7]\n")},
		{"earlier report without embedded files", "machine.go.json", "embedded host inputs changed", editRecord(func(r map[string]any) { delete(r["host_typing"].(map[string]any), "embedded_sha256") })},
		{"self-embedded report bytes", "machine.go.json", "embedded compilation report", append(bytes.Clone(files["machine.go.json"]), '\n')},
		{"target bytes", "machine.go", "target changed", append(bytes.Clone(files["machine.go"]), []byte("// edit\n")...)},
		{"target control", "machine.go", "outside the admitted", bytes.Replace(files["machine.go"], []byte("err != nil"), []byte("err == nil"), 1)},
		{"certificate", "machine.go.proof.lean", "certificate does not match", append(bytes.Clone(files["machine.go.proof.lean"]), []byte("\n#error \"UNTRUSTED_CERTIFICATE_EXECUTED\"\n")...)},
		{"format", "machine.go.json", "format changed", editRecord(func(r map[string]any) { r["format"] = "unrecognized" })},
		{"assumptions", "machine.go.json", "assumptions changed", editRecord(func(r map[string]any) { r["assumptions"] = []string{} })},
		{"claims", "machine.go.json", "checked claims changed", editRecord(func(r map[string]any) { r["checked"] = []string{"all runtime behavior proved"} })},
		{"residual", "machine.go.json", "residual obligations changed", editRecord(func(r map[string]any) { r["residual"].(map[string]any)["HasSession"] = true })},
		{"proof inputs", "machine.go.json", "proof inputs or certificate changed", editRecord(func(r map[string]any) { r["proof"].(map[string]any)["inputs_sha256"] = "stale" })},
		{"unknown field", "machine.go.json", "unknown field", editRecord(func(r map[string]any) { r["unrecognized"] = true })},
		{"extra record", "machine.go.json", "one JSON object", append(bytes.Clone(files["machine.go.json"]), []byte("{}")...)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for name, data := range files {
				write(name, data)
			}
			write(tc.file, tc.data)
			run(t, tc.want)
		})
	}
	t.Run("self-consistent false claim", func(t *testing.T) {
		for name, data := range files {
			write(name, data)
		}
		p, err := lang.Parse("source.koto", bytes.NewReader(files["source.koto"]))
		if err != nil {
			t.Fatal(err)
		}
		residual, err := lang.Check(p)
		if err != nil {
			t.Fatal(err)
		}
		binding, err := gogen.ReadBinding(bytes.NewReader(files["host.json"]), p)
		if err != nil {
			t.Fatal(err)
		}
		wrong := bytes.Replace(files["machine.go"], []byte("SendBool(true)"), []byte("SendBool(false)"), 1)
		actions, err := gogen.Recognize(wrong, p, binding)
		if err != nil {
			t.Fatal(err)
		}
		certificate := lang.Certificate(p, residual, actions)
		write("machine.go", wrong)
		write("machine.go.proof.lean", []byte(certificate))
		// The host embeds its own report. Preserve its canonical byte layout
		// so the changed target and claim reach the independent Lean check.
		report := bytes.Replace(files["machine.go.json"], []byte(verify.Digest(files["machine.go"])), []byte(verify.Digest(wrong)), 1)
		report = bytes.Replace(report, []byte(verify.Digest(files["machine.go.proof.lean"])), []byte(verify.Digest([]byte(certificate))), 1)
		write("machine.go.json", report)
		run(t, "Lean validation")
	})
}

func TestCheckSavedRelocation(t *testing.T) {
	binary := cliBinary(t)
	examples := filepath.Join("..", "..", "examples", "branching")
	oldFile := filepath.Join(examples, "echo.kir")
	newFile := filepath.Join(examples, "echo-revised.kir")
	read := func(path string) lang.Endpoint {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		e, err := lang.ReadEndpoint(path, data)
		if err != nil {
			t.Fatal(err)
		}
		return e
	}
	cert, err := read(oldFile).RelocationTable(read(newFile))
	if err != nil {
		t.Fatal(err)
	}
	const rows = "[null,8,7,6,5,null,null,null,null]\n"
	wrong := strings.Replace(rows, ",7,", ",3,", 1)
	for _, tc := range []struct {
		name, table, proof, want string
		withReport               bool
	}{
		{"wrong destination", wrong, cert, "resume.json differs from the checked projection", false},
		{"changed companion", rows, cert + "\n", "resume.json.proof.lean differs from the checked projection", false},
		{"different bytes in the Go host", rows, cert, "differs from the certified resume table", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "resume.json")
			files := map[string]string{path: tc.table, path + ".proof.lean": tc.proof}
			args := []string{"relocate", "-check", "-o", path}
			if tc.withReport {
				report := filepath.Join(filepath.Dir(path), "role.go.json")
				data, err := json.Marshal(map[string]gogen.HostEvidence{"host_typing": {Embedded: map[string]string{
					"resume.json": verify.Digest([]byte(wrong)), "backup.json": verify.Digest([]byte(rows)),
				}}})
				if err != nil {
					t.Fatal(err)
				}
				files[report] = string(data)
				args = append(args, "-host-report", report)
			}
			for f, contents := range files {
				if err := os.WriteFile(f, []byte(contents), 0600); err != nil {
					t.Fatal(err)
				}
			}
			cmd := proofCommand(t, binary, append(args, oldFile, newFile)...)
			out, err := cmd.CombinedOutput()
			if err == nil || !strings.Contains(string(out), tc.want) {
				t.Fatalf("saved relocation accepted or wrong diagnostic: %v\n%s", err, out)
			}
			for f, contents := range files {
				got, err := os.ReadFile(f)
				if err != nil || string(got) != contents {
					t.Fatalf("check changed %s: %v", f, err)
				}
			}
		})
	}
}

func TestRelocateEndpointSource(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	run := func(stdin []byte, wantError string, args ...string) string {
		t.Helper()
		cmd := proofCommand(t, binary, append([]string{"relocate"}, args...)...)
		cmd.Stdin = bytes.NewReader(stdin)
		out, err := cmd.CombinedOutput()
		if wantError != "" {
			if err == nil || !strings.Contains(string(out), wantError) {
				t.Fatalf("relocate %v: want %q, got %v\n%s", args, wantError, err, out)
			}
		} else if err != nil {
			t.Fatalf("relocate %v: %v\n%s", args, err, out)
		}
		return string(out)
	}

	striker := filepath.Join("..", "..", "examples", "penalty-kick", "left.koto")
	original := read(striker)
	revised := bytes.Replace(original, []byte("return goal;"), []byte("return true;"), 1)
	table := filepath.Join(dir, "resume.json")
	run(revised, "", "-o", table, striker, "-")
	if got := string(read(table)); got != "[null,null,2,3,null,null]\n" {
		t.Fatalf("only the goal branch should admit the change, got %s", got)
	}
	run(revised, "no common committed path", "-pc", "4", "-o", filepath.Join(dir, "save.lean"), striker, "-")
	edited := append([]byte("// same player\n"), original...)
	if _, err := verify.RenderRelocationTable(t.Context(), string(read(table+".proof.lean")), edited, revised); err == nil || !strings.Contains(err.Error(), "source file differs") {
		t.Fatalf("table replay with an edited original: %v", err)
	}

	// The installed image places the true branch's close at 7. The direct
	// source target places it at 2. Verify both directions and input kinds.
	branching := filepath.Join("..", "..", "examples", "branching")
	echo := filepath.Join(branching, "echo.koto")
	image := read(filepath.Join(branching, "echo-relocated.kir"))
	run(image, "", "-o", table, echo, "-")
	if got := string(read(table)); got != "[0,8,7,6,5,4,3,2,1]\n" {
		t.Fatalf("lost installed image addresses: %s", got)
	}
	change := filepath.Join(dir, "close.lean")
	if got := run(image, "", "-pc", "7", "-o", change, "-", echo); got != "resume at 2 (old address 7)\n" {
		t.Fatalf("unexpected destination: %s", got)
	}
	run(image, "", "-check", "-pc", "7", "-o", change, "-", echo)
	updatedEcho := append([]byte("// same echo\n"), read(echo)...)
	if _, err := verify.CheckReplacement(t.Context(), string(read(change)), image, updatedEcho); err == nil || !strings.Contains(err.Error(), "source file differs") {
		t.Fatalf("single-address replay with an edited revision: %v", err)
	}
}
