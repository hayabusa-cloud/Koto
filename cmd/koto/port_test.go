// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestProtocolArtifacts(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	write := func(name, data string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	run := func(args ...string) []byte {
		t.Helper()
		out, err := proofCommand(t, bin, args...).CombinedOutput()
		if err != nil {
			t.Fatalf("koto %v: %v\n%s", args, err, out)
		}
		return out
	}
	src := write("vote.koto", "protocol Vote { send true; send false; close; return (); }\n")
	ir := filepath.Join(dir, "vote.kir")
	run("ir", "-o", ir, src)
	source, image := read(src), read(ir)
	checkImageSuffix(t, bin, image)
	cert := string(read(ir + ".proof.lean"))
	if _, err := verify.CheckImage(t.Context(), cert, image); err != nil {
		t.Fatal(err)
	}
	if _, err := verify.CheckImage(t.Context(), cert, bytes.TrimSpace(image)); err == nil || !strings.Contains(err.Error(), "protocol image differs") {
		t.Fatalf("changed image: %v", err)
	}
	if _, err := verify.CheckImageSource(t.Context(), cert, image, bytes.TrimSpace(source)); err == nil || !strings.Contains(err.Error(), "protocol source differs") {
		t.Fatalf("changed source: %v", err)
	}

	write("go.mod", "module example.org/vote\n\ngo 1.27\n")
	write("rules.txt", "first")
	write("host.go", `package vote
import _ "embed"
//go:embed rules.txt
var rules string
type Host struct{}
func (*Host) Send(uint32) (uint64, error) { return 1, nil }
func (*Host) Close() (uint64, error) { return 0, nil }
`)
	binding := write("host.json", `{"package":"vote","machine":"Vote","host":"Host","methods":{"send.Bool":"Send","close":"Close"}}`)
	target := filepath.Join(dir, "vote.go")
	var previous []byte
	for _, tc := range []struct {
		path         string
		input, other []byte
	}{{src, source, image}, {ir, image, source}} {
		var report struct {
			Format, Source       string
			Digest               string            `json:"source_sha256"`
			Required             []string          `json:"required_bindings"`
			Signatures           map[string]string `json:"go_signatures"`
			Result               string            `json:"result_type"`
			Actions              int
			Interface            lang.Protocol
			Residual             *lang.Residual
			Proof                verify.Evidence
			Checked, Assumptions []string
		}
		out := run("check", "-json", tc.path)
		if err := json.Unmarshal(out, &report); err != nil || report.Format != "koto/protocol/1" ||
			report.Source != tc.path || report.Digest != verify.Digest(tc.input) || report.Interface.Name != "Vote" ||
			report.Actions != 3 || report.Result != "Unit" || !slices.Equal(report.Required, []string{"close", "send.Bool"}) ||
			report.Residual == nil || report.Residual.HasSession || len(report.Residual.Resources) != 0 ||
			report.Proof.CertificateSHA256 != verify.Digest([]byte(cert)) || len(report.Checked) == 0 || len(report.Assumptions) == 0 {
			t.Fatalf("check %s: %v\n%s", tc.path, err, out)
		}
		if len(report.Signatures) != 2 || report.Signatures["send.Bool"] != "func(uint32) (uint64, error)" || report.Signatures["close"] != "func() (uint64, error)" {
			t.Fatalf("unexpected host requirements for %s: %v", tc.path, report.Signatures)
		}
		run("compile", "-binding", binding, "-host", dir, "-o", target, tc.path)
		code, proof := read(target), string(read(target+".proof.lean"))
		var evidence struct {
			Format string
			Source string `json:"source_sha256"`
			Target string `json:"target_sha256"`
			Proof  verify.Evidence
		}
		if err := json.Unmarshal(read(target+".json"), &evidence); err != nil || evidence.Format != "koto/protocol-go/1" ||
			evidence.Source != report.Digest || evidence.Target != verify.Digest(code) || evidence.Proof.CertificateSHA256 != verify.Digest([]byte(proof)) {
			t.Fatalf("Go evidence for %s: %v, %+v", tc.path, err, evidence)
		}
		if previous != nil && !bytes.Equal(code, previous) {
			t.Fatal("changing input representation changed the emitted Go")
		}
		previous = code
		if _, err := verify.CheckImageSource(t.Context(), proof, code, tc.input); err != nil {
			t.Fatal(err)
		}
		if _, err := verify.CheckImageSource(t.Context(), proof, code, tc.other); err == nil || !strings.Contains(err.Error(), "protocol artifact or source differs") {
			t.Fatalf("substituted input for %s: %v", tc.path, err)
		}
	}
	proof := string(read(target + ".proof.lean"))
	if _, err := verify.CheckImage(t.Context(), proof, previous); err == nil || !strings.Contains(err.Error(), "expected artifact and source") {
		t.Fatalf("omitted compilation input: %v", err)
	}
	if _, err := verify.CheckImageSource(t.Context(), proof, bytes.TrimSpace(previous), image); err == nil || !strings.Contains(err.Error(), "protocol artifact or source differs") {
		t.Fatalf("changed Go: %v", err)
	}
	check := []string{"check", "-binding", binding, "-host", dir, "-target", target, ir}
	// A linked Go target carries no host record. Recheck the bound machine
	// and both companions after refusing either kind of linked output.
	for _, mode := range [][]string{{"-package", "vote"}, {"-transport", "stream"}} {
		args := append([]string{"link", "-protocol", "-role", "table", "-o", target}, mode...)
		out, err := proofCommand(t, bin, append(args, "../../examples/framed/testdata/award/round.json")...).CombinedOutput()
		if err == nil || !bytes.Contains(out, []byte("has a host record")) {
			t.Fatalf("link %v over bound target: %v\n%s", mode, err, out)
		}
	}
	run(check...)

	// A stale input should explain the failure even without Lean. Only an
	// exact match reaches proof replay, which still requires the toolchain.
	t.Setenv("ELAN_HOME", t.TempDir())
	reject := func(want string) {
		t.Helper()
		out, err := proofCommand(t, bin, check...).CombinedOutput()
		if err == nil || !bytes.Contains(out, []byte(want)) || bytes.Contains(out, []byte("verified ")) {
			t.Fatalf("expected %q: %v\n%s", want, err, out)
		}
	}
	write("rules.txt", "second")
	reject(`evidence mismatch: host_typing.embedded_sha256["rules.txt"] differs`)
	write("rules.txt", "first")
	for _, path := range []string{target, target + ".proof.lean", target + ".json"} {
		name := filepath.Base(path)
		original := string(read(path))
		write(name, original+"\n")
		reject(name + " differs from the checked projection")
		if string(read(path)) != original+"\n" {
			t.Fatalf("checking a saved protocol rewrote %s", name)
		}
		write(name, original)
	}
	reject("is not installed")
}

func TestLinkedTargets(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	path := "../../examples/framed/testdata/award/round.json"
	for _, tc := range []struct {
		name string
		mode []string
	}{
		{"table.wasm", nil},
		{"portable.go", []string{"-package", "match"}},
		{"table.go", []string{"-transport", "stream", "-package", "award"}},
	} {
		out := filepath.Join(dir, tc.name)
		args := append([]string{"link", "-protocol", "-role", "table", "-o", out}, tc.mode...)
		run := func(success bool, want string, flags ...string) {
			t.Helper()
			cmd := append(slices.Clone(args), flags...)
			got, err := proofCommand(t, bin, append(cmd, path)...).CombinedOutput()
			if success != (err == nil) || !bytes.Contains(got, []byte(want)) {
				t.Fatalf("%s: %v %s", tc.name, err, got)
			}
		}
		run(true, "")
		run(true, "verified", "-check")
		if tc.name == "portable.go" {
			code, err := os.ReadFile(out)
			if err != nil || !bytes.HasPrefix(code, []byte("package match\n")) || bytes.Contains(code, []byte("import ")) ||
				!bytes.Contains(code, []byte("KotoCommitExchange(")) {
				t.Fatal("expected a named, provider-independent endpoint", err)
			}
			run(false, ".go differs", "-package", "other", "-check")
		}
		if err := os.WriteFile(out+".proof.lean", []byte("unrelated"), 0600); err != nil {
			t.Fatal(err)
		}
		run(false, ".proof.lean differs", "-check")
	}
}
