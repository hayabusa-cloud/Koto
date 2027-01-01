// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestPenaltyKickCLI(t *testing.T) {
	// Simulate a caller that normally leaves build products in Lake's cache.
	// Use a private cache unless the caller already opted into cache writes.
	if os.Getenv("LAKE_ARTIFACT_CACHE") != "true" {
		t.Setenv("LAKE_CACHE_DIR", t.TempDir())
	}
	t.Setenv("LAKE_ARTIFACT_CACHE", "true")
	t.Setenv("LAKE_RESTORE_ARTIFACTS", "false")
	binary := cliBinary(t)
	example := filepath.Join("..", "..", "examples", "penalty-kick")
	dir := t.TempDir()
	image := filepath.Join(dir, "referee.kir")
	target := filepath.Join(dir, "referee.go")
	for _, args := range [][]string{
		{"link", filepath.Join(example, "round.json")},
		{"ir", "-o", image, filepath.Join(example, "referee.koto")},
		{"compile", "-o", target, image},
	} {
		if out, err := proofCommand(t, binary, args...).CombinedOutput(); err != nil {
			t.Fatalf("koto %v: %v\n%s", args, err, out)
		}
	}
	if err := os.CopyFS(dir, os.DirFS(filepath.Join(example, "testdata"))); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", "referee.go", "referee_test.go")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("generated referee: %v\n%s", err, out)
	}
}

func TestTargetSourceAndImage(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	// The unused vote lets IR export share the two continuations.
	source := []byte("// 選手 🎮\nsession ?Bool.end; recv Bool as vote; close; return ();\n")
	input := filepath.Join(dir, "vote.koto")
	if err := os.WriteFile(input, source, 0600); err != nil {
		t.Fatal(err)
	}
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	run := func(stdin []byte, args ...string) {
		t.Helper()
		cmd := proofCommand(t, binary, args...)
		cmd.Stdin = bytes.NewReader(stdin)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("koto %v: %v\n%s", args, err, out)
		}
	}
	direct := filepath.Join(dir, "direct.ts")
	portable := filepath.Join(dir, "vote.kir")
	exported := filepath.Join(dir, "exported.ts")
	run(nil, "compile", "-o", direct, input)
	run(source, "check", "-target", direct, "-")
	run(nil, "ir", "-o", portable, input)
	run(nil, "compile", "-o", exported, portable)
	run(read(portable), "check", "-target", exported, "-")
	if !bytes.Equal(read(direct), read(exported)) {
		t.Fatal("source projection changed the exported layout")
	}
	cert := string(read(direct + ".proof.lean"))
	edited := bytes.Replace(source, []byte("選手"), []byte("審判"), 1)
	if _, err := verify.Main.RenderTarget(t.Context(), cert, [][]byte{edited}, ".ts"); err == nil || !strings.Contains(err.Error(), "source file differs") {
		t.Fatalf("replaying the saved source proof with an edited comment: %v", err)
	}
}

func TestIREmbeddedSourceUTF8(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	const valid = `["koto/ir/1","// Player 🎮 � \\ud800\nsession none; return ();",[["return",null]]]`
	saved := filepath.Join(dir, "saved.kir")
	export := proofCommand(t, binary, "ir", "-o", saved, "-")
	export.Stdin = strings.NewReader(valid)
	if out, err := export.CombinedOutput(); err != nil {
		t.Fatalf("export source containing literal U+FFFD: %v\n%s", err, out)
	}
	if got, err := os.ReadFile(saved); err != nil || string(got) != valid {
		t.Fatalf("export changed the supplied image: %q, %v", got, err)
	}
	// Replay the saved companion independently of the Go image reader.
	proof, err := os.ReadFile(saved + ".proof.lean")
	if err != nil {
		t.Fatal(err)
	}
	escaped := strings.Replace(valid, "🎮 �", `\uD83C\udfAE \uFfFd`, 1)
	if _, err := verify.CheckImage(t.Context(), string(proof), []byte(escaped)); err != nil {
		t.Errorf("valid Unicode escapes: %v", err)
	}
	damaged := strings.Replace(valid, "�", `\ud800`, 1)
	if _, err := verify.CheckImage(t.Context(), string(proof), []byte(damaged)); err == nil || !strings.Contains(err.Error(), "surrogate") {
		t.Errorf("replay accepted a damaged source or failed for another reason: %v", err)
	}
	check := proofCommand(t, binary, "ir", "-check", "-o", saved, "-")
	check.Stdin = strings.NewReader(damaged)
	if out, err := check.CombinedOutput(); err == nil || !bytes.Contains(out, []byte("surrogate")) {
		t.Errorf("unpaired surrogate matched the saved image: %v\n%s", err, out)
	}

	invalid := strings.Replace(valid, "\uFFFD", "\xff", 1)
	input := filepath.Join(dir, "incoming.kir")
	if err := os.WriteFile(input, []byte(invalid), 0600); err != nil {
		t.Fatal(err)
	}
	output := filepath.Join(dir, "new.kir")
	for _, args := range [][]string{
		{"ir", "-o", output, input},
		{"ir", "-check", "-o", saved, "-"},
	} {
		cmd := proofCommand(t, binary, args...)
		if args[len(args)-1] == "-" {
			cmd.Stdin = strings.NewReader(invalid)
		}
		var diagnostic strings.Builder
		cmd.Stderr = &diagnostic
		if out, err := cmd.Output(); err == nil || len(out) != 0 || !strings.Contains(diagnostic.String(), "UTF-8") {
			t.Errorf("koto %v: got %v, stdout %q, stderr %q", args, err, out, diagnostic.String())
		}
	}
	for _, path := range []string{output, output + ".proof.lean"} {
		if _, err := os.Stat(path); !os.IsNotExist(err) {
			t.Errorf("unexpected artifact at %s: %v", path, err)
		}
	}
}

func TestCompactRoleImage(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	run := func(want string, args ...string) {
		t.Helper()
		out, err := proofCommand(t, binary, args...).CombinedOutput()
		if (err == nil) != (want == "") || !bytes.Contains(out, []byte(want)) {
			t.Fatalf("%v: want %q, got %v\n%s", args, want, err, out)
		}
	}
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}

	source := "../../examples/execution/round.koto"
	full, err := lang.ReadRole(source, read(source))
	if err != nil {
		t.Fatal(err)
	}
	old := filepath.Join(dir, "old.kir")
	image := filepath.Join(dir, "round.kir")
	original := lang.EncodeImage(full.Source, full.Code)
	if err := os.WriteFile(old, original, 0600); err != nil {
		t.Fatal(err)
	}
	run("expected the compact layout", "ir", "-compact", "-check", "-o", old, source)
	run("would overwrite input", "ir", "-compact", "-o", old, old)
	run("requires a recurring role", "ir", "-compact", "-o", image, "../../examples/branching/echo.koto")
	run("", "ir", "-compact", "-o", image, old)
	run("", "ir", "-compact", "-check", "-o", image, source)
	run("", "ir", "-check", "-o", image, image)
	data := read(image)
	got, err := lang.ReadRole(image, data)
	if err != nil || len(got.Code) != 6 || !bytes.Equal(original, read(old)) {
		t.Fatalf("expected a shared close and release with the input intact: %v", err)
	}
	// Keep both tables and the source proof valid, but remove the evidence
	// distinguishing target addresses. The kernel must reject this claim.
	proof := string(read(image + ".proof.lean"))
	bad := proof + "\nexample : Sharing.projection.check 0 = true := by decide +kernel\n"
	if _, err := verify.CheckImage(t.Context(), bad, data); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected Lean to reject insufficient separation evidence, got %v", err)
	}

	// Recheck pending replies and successor state under the service contract.
	gate := "../../examples/framed/gate/gate.koto"
	service := filepath.Join(dir, "gate.kir")
	run("", "ir", "-compact", "-o", service, gate)
	run("", "relocate", "-against", gate, "-o", filepath.Join(dir, "resume.json"), gate, service)
}

func TestIRPreservesInput(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	const keeper = "../../examples/penalty-kick/series/keeper.koto"
	role := filepath.Join(dir, "keeper.kir")
	if out, err := proofCommand(t, binary, "ir", "-o", role, keeper).CombinedOutput(); err != nil {
		t.Fatalf("export keeper: %v\n%s", err, out)
	}
	for _, original := range []string{"../../examples/branching/echo-relocated.kir", role} {
		t.Run(filepath.Base(original), func(t *testing.T) {
			data, err := os.ReadFile(original)
			if err != nil {
				t.Fatal(err)
			}
			checkImageSuffix(t, binary, data)
			data = append([]byte("\r\n "), data...)
			image := filepath.Join(t.TempDir(), "draft.kir")
			if err := os.WriteFile(image, data, 0600); err != nil {
				t.Fatal(err)
			}
			before, err := os.Stat(image)
			if err != nil {
				t.Fatal(err)
			}
			alias := filepath.Join(filepath.Dir(image), "linked.kir")
			if err := os.Symlink(image, alias); err != nil {
				t.Fatal(err)
			}
			for _, path := range []string{image, alias} {
				if out, err := proofCommand(t, binary, "ir", "-o", path, image).CombinedOutput(); err != nil {
					t.Fatalf("add proof: %v\n%s", err, out)
				}
				after, err := os.Stat(path)
				if err != nil || !os.SameFile(before, after) || before.Mode() != after.Mode() {
					t.Fatalf("replaced the input at %s: %v", path, err)
				}
				if got, err := os.ReadFile(path); err != nil || !bytes.Equal(got, data) {
					t.Fatalf("changed the image at %s: %v", path, err)
				}
				if out, err := proofCommand(t, binary, "ir", "-check", "-o", path, original).CombinedOutput(); err != nil {
					t.Fatalf("replay against original: %v\n%s", err, out)
				}
			}
		})
	}
}

// A stream can be positioned at a valid image inside a larger file.
// Never install a proof for just the suffix beside the whole file.
func checkImageSuffix(t *testing.T, binary string, image []byte) {
	t.Helper()
	path := filepath.Join(t.TempDir(), "stream.kir")
	const header = "next image\n"
	if err := os.WriteFile(path, append([]byte(header), image...), 0600); err != nil {
		t.Fatal(err)
	}
	proof := path + ".proof.lean"
	if err := os.WriteFile(proof, []byte("previous"), 0600); err != nil {
		t.Fatal(err)
	}
	in, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer in.Close()
	if _, err := in.Seek(int64(len(header)), io.SeekStart); err != nil {
		t.Fatal(err)
	}
	cmd := proofCommand(t, binary, "ir", "-o", path, "-")
	cmd.Stdin = in
	if out, err := cmd.CombinedOutput(); err == nil || !bytes.Contains(out, []byte("would overwrite input")) {
		t.Errorf("in-place export of a suffix: %v\n%s", err, out)
	}
	if data, err := os.ReadFile(proof); err != nil || string(data) != "previous" {
		t.Errorf("changed the previous proof: %v", err)
	}
}

func TestCheckSavedEndpointIR(t *testing.T) {
	binary := cliBinary(t)
	examples := filepath.Join("..", "..", "examples", "branching")
	source := filepath.Join(examples, "echo.koto")
	relocated := filepath.Join(examples, "echo-relocated.kir")
	dir := t.TempDir()
	image := filepath.Join(dir, "endpoint.kir")
	companion := image + ".proof.lean"
	data, err := os.ReadFile(relocated)
	if err != nil {
		t.Fatal(err)
	}
	export := proofCommand(t, binary, "ir", "-o", image, "-")
	export.Stdin = strings.NewReader(" \t\r\n" + string(data))
	if out, err := export.CombinedOutput(); err != nil {
		t.Fatalf("export relocated endpoint: %v\n%s", err, out)
	}
	read := func(t *testing.T, path string) string {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	write := func(t *testing.T, path, data string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	graph := "\n" + read(t, image) // preserve the author's JSON formatting
	proof := read(t, companion)
	edited := filepath.Join(dir, "echo.koto")
	write(t, edited, read(t, source)+"// New source revision.\n")
	for _, tc := range []struct {
		name, input, graph, proof, diagnostic string
	}{
		{"source permits relocated addresses", source, graph, proof, ""},
		{"image selects those addresses", relocated, graph, proof, ""},
		{"image selects another layout", filepath.Join(examples, "echo.kir"), graph, proof, "instruction layout differs"},
		{"source bytes changed", edited, graph, proof, "embedded source differs"},
		{"return changed", source, strings.Replace(graph, `["return",true]`, `["return",false]`, 1), proof, "differs from the source"},
		{"companion changed", source, graph, proof + "\n", "proof.lean differs"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write(t, image, tc.graph)
			write(t, companion, tc.proof)
			out, err := proofCommand(t, binary, "ir", "-check", "-o", image, tc.input).CombinedOutput()
			if tc.diagnostic == "" {
				if err != nil || !strings.Contains(string(out), "verified ") {
					t.Fatalf("verify: %v\n%s", err, out)
				}
			} else if err == nil || !strings.Contains(string(out), tc.diagnostic) {
				t.Fatalf("expected %q, got %v\n%s", tc.diagnostic, err, out)
			}
			if read(t, image) != tc.graph || read(t, companion) != tc.proof {
				t.Fatal("check changed the saved image or proof")
			}
		})
	}
}
