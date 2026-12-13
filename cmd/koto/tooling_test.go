// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/acceptance"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestToolingWithoutToolchains(t *testing.T) {
	binary := buildCLI(t)
	// Every following subprocess runs with neither Go nor elan available.
	t.Setenv("PATH", t.TempDir())
	run := func(input string, args ...string) (string, string, error) {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), binary, args...)
		cmd.Stdin = strings.NewReader(input)
		var stdout, stderr bytes.Buffer
		cmd.Stdout, cmd.Stderr = &stdout, &stderr
		err := cmd.Run()
		return stdout.String(), stderr.String(), err
	}
	for _, command := range []string{"guide", "fmt", "doctor", "infer", "ir", "target", "relocate", "refine", "specialize", "check", "compile", "verify", "trace", "link"} {
		for _, args := range [][]string{{"help", command}, {command, "--help"}} {
			out, diagnostic, err := run("", args...)
			if err != nil || diagnostic != "" || !strings.Contains(out, "Usage: koto "+command) {
				t.Fatalf("help %v: %v; %s; %s", args, err, out, diagnostic)
			}
		}
	}
	// A path expanded from an empty shell variable must not silently
	// select a different check. Diagnose it before opening any inputs.
	reject := func(want string, args ...string) {
		t.Helper()
		if out, diagnostic, err := run("", args...); err == nil || out != "" || !strings.Contains(diagnostic, want) {
			t.Errorf("invalid request %v: %v; %q; %s", args, err, out, diagnostic)
		}
	}
	for _, name := range []string{"-calls", "-replace", "-resize", "-discover"} {
		reject(name+" requires", "link", name, "", "room.json")
	}
	for _, name := range []string{"-admission", "-issuer", "-next-issuer", "-retry-policy", "-proof"} {
		reject(name+" requires", "trace", "-events", "cut.json", name+"=", "role.koto")
	}
	reject("-pool requires", "link", "-repeat", "-pool=", "room.json")
	reject("-applied requires", "link", "-discover", "policy.json", "-applied=", "pair.json")
	reject("-host-report requires", "relocate", "-check", "-host-report=", "-o", "resume.json", "old.kir", "new.kir")
	reject("-bind requires", "target", "-bind=", "-o", "client.ts", "utility.kir")
	reject("-layout requires", "refine", "-layout=", "-o", "proof.lean", "iox", "source.go")
	reject("-fifo or -placements", "link", "-fifo", "-placements", "room.json")
	reject("-fifo or -placements", "link", "-repeat", "-placements", "-fifo", "room.json")

	guide, err := os.ReadFile(filepath.Join("..", "..", "AGENTS.md"))
	if err != nil {
		t.Fatal(err)
	}
	rendered, diagnostic, err := run("", "guide")
	if err != nil || diagnostic != "" || rendered != string(guide) {
		t.Fatalf("packaged guide differs from AGENTS.md: %v; %s", err, diagnostic)
	}
	project := t.TempDir()
	if err := os.WriteFile(filepath.Join(project, "AGENTS.md"), []byte(rendered), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(project, "README.md"), []byte("[Project instructions](AGENTS.md)\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := acceptance.Static(project); err != nil {
		t.Fatalf("guide saved in a new project: %v", err)
	}
	source := "// sample\nsession none;return();"
	want := "// sample\nsession none;\nreturn ();\n"
	if out, diagnostic, err := run(source, "fmt", "-"); err != nil || out != want || diagnostic != "" {
		t.Fatalf("stdin formatting: %v; %q; %s", err, out, diagnostic)
	}
	if out, diagnostic, err := run(" \r\n[]", "check", "-json", "-"); err == nil || out != "" || !strings.Contains(diagnostic, "-: expected one koto/ir/1 image") {
		t.Fatalf("malformed image on stdin: %v; %q; %s", err, out, diagnostic)
	}
	path := filepath.Join(t.TempDir(), "source.koto")
	if err := os.WriteFile(path, []byte(source), 0640); err != nil {
		t.Fatal(err)
	}
	if out, _, err := run("", "fmt", path); err != nil || out != want {
		t.Fatalf("stdout formatting: %v; %q", err, out)
	}
	if out, diagnostic, err := run("", "fmt", "-check", path); err == nil || out != "" || !strings.Contains(diagnostic, "needs formatting") {
		t.Fatalf("format check: %v; %q; %s", err, out, diagnostic)
	}
	before, err := os.ReadFile(path)
	if err != nil || string(before) != source {
		t.Fatal("read-only formatting changed input")
	}
	if out, diagnostic, err := run("", "fmt", "-w", path); err != nil || out != "" || diagnostic != "" {
		t.Fatalf("write formatting: %v; %q; %s", err, out, diagnostic)
	}
	after, err := os.ReadFile(path)
	info, statErr := os.Stat(path)
	if err != nil || statErr != nil || string(after) != want || info.Mode().Perm() != 0640 {
		t.Fatal("write formatting failed to preserve mode or expected contents")
	}
	if out, diagnostic, err := run("", "fmt", "-check", path); err != nil || out != "" || diagnostic != "" {
		t.Fatalf("canonical check: %v; %q; %s", err, out, diagnostic)
	}
	if err := os.WriteFile(path, []byte("session none;"), 0640); err != nil {
		t.Fatal(err)
	}
	if out, _, err := run("", "fmt", "-w", path); err == nil || out != "" {
		t.Fatal("invalid input formatted")
	}
	after, err = os.ReadFile(path)
	if err != nil || string(after) != "session none;" {
		t.Fatal("failed formatting rewrote input")
	}
	for _, args := range [][]string{
		{"fmt"}, {"fmt", "-w", "-check", path}, {"fmt", "-w", "-"}, {"fmt", "-unknown"},
		{"doctor", "extra"}, {"doctor", "-timeout", "0"}, {"doctor", "-unknown"},
		{"check", "-json", "-timeout", "0", path}, {"compile", "-json"},
	} {
		if out, diagnostic, err := run("", args...); err == nil || out != "" || diagnostic == "" {
			t.Fatalf("invalid arguments %v: %v; %q; %s", args, err, out, diagnostic)
		}
	}
	if err := os.WriteFile(path, []byte(want), 0640); err != nil {
		t.Fatal(err)
	}
	if out, diagnostic, err := run("", "check", "-json", path); err == nil || out != "" || !strings.Contains(diagnostic, "Lean toolchains") {
		t.Fatalf("unchecked JSON published: %v; %q; %s", err, out, diagnostic)
	}
	out, diagnostic, err := run("", "doctor", "-json")
	var report struct {
		Format string
		Ready  bool
		Checks []struct{ Name, Error string }
	}
	if err == nil || !strings.Contains(diagnostic, "prerequisites failed") || json.Unmarshal([]byte(out), &report) != nil || report.Ready || report.Format != "koto/doctor/1" || len(report.Checks) != 2 {
		t.Fatalf("missing tools: %v; %s; %s", err, out, diagnostic)
	}
	for _, check := range report.Checks {
		if check.Error == "" {
			t.Fatalf("missing tool %s not reported", check.Name)
		}
	}
	if out, diagnostic, err := run("", "doctor"); err == nil || !strings.HasPrefix(out, "Koto; built with ") || !strings.Contains(diagnostic, "prerequisites failed") {
		t.Fatalf("text diagnosis: %v; %s; %s", err, out, diagnostic)
	}
	if err := os.WriteFile(path, []byte("session none;\nreturn missing;\n"), 0640); err != nil {
		t.Fatal(err)
	}
	if out, diagnostic, err := run("", "check", "-json", path); err == nil || out != "" || !strings.Contains(diagnostic, path+`:2:8: unbound value "missing"`) {
		t.Fatalf("unlocated return error: %v; %q; %s", err, out, diagnostic)
	}
	link := filepath.Join(filepath.Dir(path), "linked.koto")
	if err := os.Symlink(path, link); err != nil {
		t.Fatal(err)
	}
	if _, diagnostic, err := run("", "fmt", "-w", link); err == nil || !strings.Contains(diagnostic, "regular file") {
		t.Fatalf("symlink replacement accepted: %v; %s", err, diagnostic)
	}
}

func TestSpecializeStdin(t *testing.T) {
	binary := cliBinary(t)
	path := filepath.Join("..", "..", "examples", "roles.kir")
	source, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	result := filepath.Join(t.TempDir(), "prefix.json")
	run := func(input []byte, args ...string) (string, error) {
		args = append([]string{"specialize", "-prefix", "-fuel", "2", "-o", result}, args...)
		cmd := proofCommand(t, binary, args...)
		cmd.Stdin = bytes.NewReader(input)
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	if out, err := run(source, "-"); err != nil {
		t.Fatalf("specialize from stdin: %v\n%s", err, out)
	}
	if out, err := run(nil, "-check", path); err != nil {
		t.Fatalf("recheck from file: %v\n%s", err, out)
	}
	if out, err := run(append(bytes.Clone(source), ' '), "-check", "-"); err == nil || !strings.Contains(out, result+".proof.lean differs") {
		t.Fatalf("recheck with changed whitespace: %v\n%s", err, out)
	}
	if out, err := run(source, "-check", "-"); err != nil {
		t.Fatalf("recheck original bytes after rejection: %v\n%s", err, out)
	}
}

func TestCheckedSourceReportAndDoctor(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	source := []byte("resource buffer payload; session !Bool.?Unit.end; send true; return false;")
	path := filepath.Join(dir, "source.koto")
	if err := os.WriteFile(path, source, 0600); err != nil {
		t.Fatal(err)
	}
	// An installed binary uses embedded proof inputs outside the source checkout.
	cmd := proofCommand(t, binary, "check", "-json", path)
	cmd.Dir = dir
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("check JSON: %v\n%s", err, output)
	}
	type checkReport struct {
		Format, Source       string
		SourceSHA256         string `json:"source_sha256"`
		Actions              int
		Result               lang.Value
		Required             []string `json:"required_bindings"`
		Residual             lang.Residual
		Proof                verify.Evidence
		Checked, Assumptions []string
	}
	var record checkReport
	if err := json.Unmarshal(output, &record); err != nil {
		t.Fatal(err)
	}
	if record.Format != "koto/check/1" || record.SourceSHA256 != verify.Digest(source) || record.Actions != 1 || record.Result != (lang.Value{Type: lang.Bool}) || len(record.Required) != 1 || record.Required[0] != "send.bool" || len(record.Residual.Resources) != 1 || record.Residual.Resources[0].Name != "payload" || !record.Residual.HasSession || len(record.Residual.Session) != 1 || record.Residual.Session[0] != (lang.SessionAction{Type: lang.Unit}) || record.Proof.CertificateSHA256 == "" || record.Proof.InputsSHA256 == "" || len(record.Checked) == 0 || len(record.Assumptions) == 0 {
		t.Fatalf("incomplete source report: %s", output)
	}
	cmd = proofCommand(t, binary, "check", "-json", "-")
	cmd.Dir = dir
	cmd.Stdin = bytes.NewReader(source)
	output, err = cmd.CombinedOutput()
	var piped checkReport
	if err != nil || json.Unmarshal(output, &piped) != nil || piped.Source != "-" || record.Source != path {
		t.Fatalf("stdin check: %v\n%s", err, output)
	}
	piped.Source = record.Source
	if !reflect.DeepEqual(piped, record) {
		t.Fatalf("stdin and file reports differ: %#v, %#v", piped, record)
	}
	before := append([]byte(nil), source...)
	after, err := os.ReadFile(path)
	if err != nil || !bytes.Equal(before, after) {
		t.Fatal("checking rewrote input")
	}
	cmd = exec.CommandContext(t.Context(), binary, "doctor", "-json")
	cmd.Dir = dir
	output, err = cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("doctor: %v\n%s", err, output)
	}
	var report struct {
		Ready  bool
		Scope  string
		Inputs string `json:"proof_inputs_sha256"`
	}
	if err := json.Unmarshal(output, &report); err != nil || !report.Ready || report.Inputs != record.Proof.InputsSHA256 || !strings.Contains(report.Scope, "tool availability only") {
		t.Fatalf("doctor: %v\n%s", err, output)
	}
}
