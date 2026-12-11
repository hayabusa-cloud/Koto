// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package verify_test

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func TestIndependentImageReplayRejectsChangedReturn(t *testing.T) {
	requireLean(t)
	file := filepath.Join("..", "..", "examples", "branching", "echo.kir")
	image, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	proof, err := os.ReadFile(file + ".proof.lean")
	if err != nil {
		t.Fatal(err)
	}
	e, err := lang.ReadEndpoint(file, image)
	if err != nil {
		t.Fatal(err)
	}
	source, err := os.ReadFile(filepath.Join(filepath.Dir(file), "echo.koto"))
	if err != nil || string(source) != e.Source {
		t.Fatalf("saved image and example source disagree: %v", err)
	}
	tree, out, err := e.Elaborate()
	if err != nil || string(proof) != lang.ImageCertificate(e, tree, out, e.Image) {
		t.Fatalf("saved example proof is stale: %v", err)
	}
	changed := bytes.Replace(image, []byte(`["return",true]`), []byte(`["return",false]`), 1)
	if bytes.Equal(image, changed) {
		t.Fatal("fixture needs a true return")
	}
	if _, err := verify.CheckImage(t.Context(), string(proof), changed); err == nil || !strings.Contains(err.Error(), "differs from the proved source or control graph") {
		t.Fatalf("independent Lean input check: %v", err)
	}
	if _, err := verify.CheckImageSource(t.Context(), string(proof), image, append(source, '\n')); err == nil || !strings.Contains(err.Error(), "source file differs from the proved endpoint source") {
		t.Fatalf("independent Lean source check: %v", err)
	}
}

func requireLean(t *testing.T) {
	t.Helper()
	selector, err := fs.ReadFile(koto.ProofFiles(), "lean-toolchain")
	if err != nil {
		t.Fatal(err)
	}
	output, err := exec.Command("elan", "toolchain", "list").Output()
	if err != nil || !strings.Contains(string(output), strings.TrimSpace(string(selector))) {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal("pinned Lean toolchain is required")
		}
		t.Skip("pinned Lean toolchain is unavailable; set KOTO_REQUIRE_LEAN=1 to require it")
	}
}

func TestInspectToolchainDiscoveryPreservesDeadline(t *testing.T) {
	dir := t.TempDir()
	ready := filepath.Join(dir, "ready")
	elan := filepath.Join(dir, "elan")
	script := "#!/bin/sh\n: > \"$KOTO_TEST_ELAN_READY\"\nexec /usr/bin/sleep 30\n"
	if err := os.WriteFile(elan, []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", dir)
	t.Setenv("KOTO_TEST_ELAN_READY", ready)

	ctx, cancel := context.WithTimeout(t.Context(), time.Second)
	defer cancel()
	done := make(chan error, 1)
	go func() {
		_, err := verify.InspectToolchain(ctx)
		done <- err
	}()
	for {
		if _, err := os.Stat(ready); err == nil {
			break
		} else if !errors.Is(err, os.ErrNotExist) {
			t.Fatal(err)
		}
		select {
		case <-ctx.Done():
			t.Fatal("fake elan did not start before the deadline")
		case <-time.After(time.Millisecond):
		}
	}
	err := <-done
	if !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("toolchain discovery did not preserve the deadline: %v", err)
	}
	var exit *exec.ExitError
	if !errors.As(err, &exit) {
		t.Fatalf("toolchain discovery did not preserve the process error: %v", err)
	}
}

func TestLobbyReceiptProof(t *testing.T) {
	requireLean(t)
	source, err := os.ReadFile(filepath.Join("..", "..", "examples", "lobby", "receipts.lean"))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := verify.Check(t.Context(), string(source)); err != nil {
		t.Fatal(err)
	}
}

func TestReplacementRejectsWrongFuture(t *testing.T) {
	requireLean(t)
	read := func(name string) (lang.Endpoint, []byte) {
		t.Helper()
		path := filepath.Join("..", "..", "examples", "branching", name)
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		e, err := lang.ReadEndpoint(path, data)
		if err != nil {
			t.Fatal(err)
		}
		return e, data
	}
	old, before := read("echo.kir")
	next, after := read("echo-relocated.kir")
	to, cert, err := old.Relocation(next, 2)
	if err != nil || to != 7 {
		t.Fatalf("expected old 2 to resume at 7, got %d, %v", to, err)
	}
	// Both 3 and 7 close the session and release the buffer. Their final
	// Boolean replies distinguish them after those two identical offers.
	wrong := strings.Replace(cert, "def newPC := 7", "def newPC := 3", 1)
	if _, err := verify.CheckReplacement(t.Context(), wrong, before, after); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("wrong resume address: %v", err)
	}
	if _, err := verify.CheckReplacement(t.Context(), cert, before, before); err == nil || !strings.Contains(err.Error(), "differs from the proved source or control graph") {
		t.Fatalf("wrong second file: %v", err)
	}
	revised, data := read("echo-revised.kir")
	to, cert, err = old.Relocation(revised, 2)
	if err != nil || to != 7 {
		t.Fatalf("revised echo: got %d, %v", to, err)
	}
	saved, err := os.ReadFile(filepath.Join("..", "..", "examples", "branching", "echo-change.proof.lean"))
	if err != nil {
		t.Fatal(err)
	}
	if string(saved) != cert {
		t.Fatal("saved echo revision proof differs from the current certificate")
	}
	// Both new close addresses now return true. Only 7 is reached by the
	// certified earlier receive and send. Future equivalence alone accepts 3.
	wrong = strings.Replace(cert, "def newPC := 7", "def newPC := 3", 1)
	if _, err := verify.CheckReplacement(t.Context(), wrong, before, data); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("wrong common path: %v", err)
	}
	changedSource := lang.EncodeImage("// separately valid source\n"+revised.Source, revised.Image)
	if _, err := verify.CheckReplacement(t.Context(), cert, before, changedSource); err == nil || !strings.Contains(err.Error(), "differs from the proved source or control graph") {
		t.Fatalf("substituted source with identical instructions: %v", err)
	}
}

func TestRelocationTableAtSharedAddresses(t *testing.T) {
	requireLean(t)
	image := func(source string, share bool) (lang.Endpoint, []byte) {
		t.Helper()
		p, err := lang.Parse("role.koto", strings.NewReader(source))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := lang.Elaborate(p)
		if err != nil {
			t.Fatal(err)
		}
		code := tree.Lower()
		if share {
			code = tree.Compact()
		}
		data := lang.EncodeImage(source, code)
		e, err := lang.ReadEndpoint("role.kir", data)
		if err != nil {
			t.Fatal(err)
		}
		return e, data
	}
	const entry = "resource buffer payload; session ?Bool.!Bool.?Bool.end; recv Bool as vote; "
	const finish = "send vote; recv Bool as receipt; close; release payload; "
	const original = entry + "send vote; recv Bool; close; release payload; return true;"
	old, before := image(original, true)
	for _, tc := range []struct {
		name, source string
		firstTrue    bool
	}{
		{"both routes", entry + finish + "return true;", true},
		{"false route only", entry + "if vote { " + finish + "return false; } else { " + finish + "return true; }", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			next, after := image(tc.source, false)
			cert, err := old.RelocationTable(next)
			if err != nil {
				t.Fatal(err)
			}
			got, err := verify.RenderRelocationTable(t.Context(), cert, before, after)
			if err != nil {
				t.Fatal(err)
			}
			var rows []*int
			if err := json.Unmarshal(got, &rows); err != nil || len(rows) != len(old.Image) {
				t.Fatalf("table %s for %d instructions: %v", got, len(old.Image), err)
			}
			shared := old.Image[old.Image[0].Next].Next
			send := next.Image[0].No
			if tc.firstTrue {
				send = next.Image[0].Next
			}
			if rows[shared] == nil || *rows[shared] != next.Image[send].Next {
				t.Fatalf("shared receive at %d should follow send at %d: %s", shared, send, got)
			}
			for pc, row := range rows {
				dst, _, err := old.Relocation(next, pc)
				if (err != nil) != (row == nil) || (row != nil && *row != dst) {
					t.Fatalf("old address %d: single check gave %d, %v; table %s", pc, dst, err, got)
				}
			}
		})
	}
}

func TestRelocationAcrossSharedReceiveChain(t *testing.T) {
	requireLean(t)
	const count = 40
	for _, forward := range []bool{false, true} {
		t.Run(fmt.Sprintf("forward=%t", forward), func(t *testing.T) {
			checkReceiveLayout(t, count, forward)
		})
	}
}

func checkReceiveLayout(t *testing.T, count int, forward bool) {
	t.Helper()
	var source strings.Builder
	round := "?Bool."
	wantRows := count + 2
	if forward {
		round += "!Bool."
		wantRows += 2 * count
	}
	source.WriteString("session " + strings.Repeat(round, count) + "end;\n")
	for i := range count {
		fmt.Fprintf(&source, "recv Bool as x%d;\n", i)
		if forward {
			fmt.Fprintf(&source, "send x%d;\n", i)
		}
	}
	source.WriteString("close; return ();")
	p, err := lang.Parse("votes.koto", strings.NewReader(source.String()))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := lang.Elaborate(p)
	if err != nil {
		t.Fatal(err)
	}
	code := tree.Compact()
	if len(code) != wantRows {
		t.Fatalf("got %d rows", len(code))
	}
	// Keep entry at zero and reverse every other address.
	permute := func(pc int) int {
		if pc == 0 {
			return 0
		}
		return len(code) - pc
	}
	revised := make([]lang.Instruction, len(code))
	for i, row := range code {
		row.Next, row.No = permute(row.Next), permute(row.No)
		revised[permute(i)] = row
	}
	oldCode := code
	var common int
	if forward {
		// The old layout has separate copies of the second receive. Both
		// must resume at its single address in the new layout.
		trueSend := code[0].Next
		common = code[trueSend].Next
		oldCode = append(slices.Clone(code), code[common])
		oldCode[trueSend].Next = len(code)
	}
	before, after := lang.EncodeImage(source.String(), oldCode), lang.EncodeImage(source.String(), revised)
	old, err := lang.ReadEndpoint("old.kir", before)
	if err != nil {
		t.Fatal(err)
	}
	next, err := lang.ReadEndpoint("new.kir", after)
	if err != nil {
		t.Fatal(err)
	}
	cert, err := old.RelocationTable(next)
	if err != nil {
		t.Fatal(err)
	}
	raw, err := verify.RenderRelocationTable(t.Context(), cert, before, after)
	if err != nil {
		t.Fatal(err)
	}
	var rows []*int
	if err := json.Unmarshal(raw, &rows); err != nil || len(rows) != len(oldCode) {
		t.Fatalf("unexpected relocation table %s: %v", raw, err)
	}
	for pc, dst := range rows {
		want := pc
		if pc == len(code) {
			want = common
		}
		if dst == nil || *dst != permute(want) {
			t.Fatalf("wrong destination for old address %d: %s", pc, raw)
		}
	}
	if forward {
		reverse, err := next.RelocationTable(old)
		if err != nil {
			t.Fatal(err)
		}
		// Both copies have identical futures. The true arm reaches the
		// appended copy first, even though its address is larger.
		back, err := verify.RenderRelocationTable(t.Context(), reverse, after, before)
		if err != nil {
			t.Fatal(err)
		}
		if err := json.Unmarshal(back, &rows); err != nil || len(rows) != len(revised) {
			t.Fatalf("unexpected reverse table %s: %v", back, err)
		}
		for i, dst := range rows {
			want := permute(i)
			if want == common {
				want = len(code)
			}
			if dst == nil || *dst != want {
				t.Fatalf("reverse relocation at %d: want %d, got %s", i, want, back)
			}
		}
		wrong := strings.Replace(cert, "def destination (i : Nat) : Nat := ", "def destination (i : Nat) : Nat := if i == 1 then 0 else ", 1)
		if wrong == cert {
			t.Fatal("missing checked layout map")
		}
		if _, err := verify.RenderRelocationTable(t.Context(), wrong, before, after); err == nil || !strings.Contains(err.Error(), "LayoutMap.checks") {
			t.Fatalf("expected rejection of the changed destination, got %v", err)
		}
	}
}

func TestTraceRejectsFalseRetirement(t *testing.T) {
	requireLean(t)
	p, err := lang.Parse("test.koto", strings.NewReader("resource buffer payload; session none; return ();"))
	if err != nil {
		t.Fatal(err)
	}
	r, err := trace.Check(p, []byte(`{"requests":[{"token":7,"generation":1,"loans":["payload"]}],"events":[{"kind":"admit","token":7,"generation":1}]}`))
	if err != nil {
		t.Fatal(err)
	}
	falseClaim := strings.Replace(r.Certificate, "live := [⟨7, 1⟩]", "live := []", 1)
	if falseClaim == r.Certificate {
		t.Fatal("test did not alter final live loans")
	}
	if _, err := verify.Check(t.Context(), falseClaim); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected false final-state rejection, got %v", err)
	}
}

func TestTracePollBudgetCertificates(t *testing.T) {
	requireLean(t)
	p, err := lang.Parse("test.koto", strings.NewReader("resource buffer payload; session end; close; release payload; return ();"))
	if err != nil {
		t.Fatal(err)
	}
	data := `{"requests":[],"max_noncommitting":18446744073709551615,"events":[{"kind":"poll","progress":9,"control":"errMore"}]}`
	r, err := trace.Check(p, []byte(data))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, old, replacement string
	}{
		{"large bound accepted", "", ""},
		{"false credit rejected", "some 18446744073709551614 := by decide", "some 18446744073709551615 := by decide"},
		{"wrapped bound rejected", "= 36893488147419103232 ∧", "= 0 ∧"},
		{"false poll count rejected", ".length = 1 ∧", ".length = 0 ∧"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			certificate := r.Certificate
			if tc.old != "" {
				certificate = strings.Replace(certificate, tc.old, tc.replacement, 1)
				if certificate == r.Certificate {
					t.Fatal("test did not change the certificate")
				}
			}
			_, err := verify.Check(t.Context(), certificate)
			if tc.old == "" {
				if err != nil {
					t.Fatal(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), "decide") {
				t.Fatalf("expected false-claim rejection, got %v", err)
			}
		})
	}
}

func TestCertificateRejectsWrongClaims(t *testing.T) {
	requireLean(t)
	p, err := lang.Parse("test.koto", strings.NewReader("resource fd socket; session !Bool.end; send true; return ();"))
	if err != nil {
		t.Fatal(err)
	}
	out, err := lang.Check(p)
	if err != nil {
		t.Fatal(err)
	}
	wrongTarget := append([]lang.Action(nil), p.Actions...)
	wrongTarget[0].Value.Bool = false
	wrongResidual := out
	wrongResidual.Resources = nil
	for name, certificate := range map[string]string{
		"altered payload": lang.Certificate(p, out, wrongTarget),
		"lost resource":   lang.Certificate(p, wrongResidual, p.Actions),
	} {
		t.Run(name, func(t *testing.T) {
			_, err := verify.Check(t.Context(), certificate)
			if err == nil || !strings.Contains(err.Error(), "decide") {
				t.Fatalf("expected a failed claim, got %v", err)
			}
		})
	}
}

func TestBranchCertificateRejectsChangedDecision(t *testing.T) {
	requireLean(t)
	p, err := lang.Parse("branch.koto", strings.NewReader("session ?Bool.end; recv Bool as x; return x;"))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := lang.Elaborate(p)
	if err != nil {
		t.Fatal(err)
	}
	code := tree.Lower()
	code[0].Next, code[0].No = code[0].No, code[0].Next
	if _, err := verify.Check(t.Context(), lang.BranchCertificate(p, tree, out, code)); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("accepted a graph that reverses received values: %v", err)
	}
}

func TestWholeLibraryAudit(t *testing.T) {
	requireLean(t)
	// This test checks the audit's diagnostics while changing its proof inputs.
	t.Setenv("LAKE_CACHE_DIR", t.TempDir())
	dir := t.TempDir()
	inputs := koto.ProofFiles()
	if err := fs.WalkDir(inputs, ".", func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			return os.MkdirAll(filepath.Join(dir, path), 0700)
		}
		data, err := fs.ReadFile(inputs, path)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dir, path), data, 0600)
	}); err != nil {
		t.Fatal(err)
	}
	toolchain, err := fs.ReadFile(inputs, "lean-toolchain")
	if err != nil {
		t.Fatal(err)
	}
	build := func(t *testing.T, want string) {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), "elan", "run", strings.TrimSpace(string(toolchain)), "lake", "build")
		cmd.Dir = dir
		for _, value := range os.Environ() {
			key, _, _ := strings.Cut(value, "=")
			if key != "LEAN_PATH" && key != "LEAN_SRC_PATH" && key != "LEAN_SYSROOT" && key != "ELAN_TOOLCHAIN" {
				cmd.Env = append(cmd.Env, value)
			}
		}
		output, err := cmd.CombinedOutput()
		if want == "" {
			if err != nil || !strings.Contains(string(output), "project theorems") {
				t.Fatalf("fresh audit failed: %v\n%s", err, output)
			}
		} else if err == nil || !strings.Contains(string(output), want) {
			t.Fatalf("expected %q: %v\n%s", want, err, output)
		}
	}
	build(t, "")
	original, err := fs.ReadFile(inputs, "Proof/Examples.lean")
	if err != nil {
		t.Fatal(err)
	}
	config, err := fs.ReadFile(inputs, "lakefile.toml")
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ name, prefix, suffix, want string }{
		{"private sorry", "", "\nset_option warningAsError false in\nprivate theorem auditProbeSorry : True := sorryAx True false\n", "Unapproved transitive axiom sorryAx"},
		{"unused local axiom", "", "\naxiom auditProbeLocal : True\n", "Project-local axiom is not permitted"},
		{"foreign transitive axiom", "import Upstream\n", "\nprivate theorem auditProbeForeign : True := Foreign.unchecked\n", "Unapproved transitive axiom Foreign.unchecked"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if err := os.WriteFile(filepath.Join(dir, "Proof/Examples.lean"), []byte(tc.prefix+string(original)+tc.suffix), 0600); err != nil {
				t.Fatal(err)
			}
			if tc.prefix != "" {
				if err := os.WriteFile(filepath.Join(dir, "Upstream.lean"), []byte("namespace Foreign\naxiom unchecked : True\nend Foreign\n"), 0600); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(dir, "lakefile.toml"), append(config, []byte("\n[[lean_lib]]\nname = \"Upstream\"\n")...), 0600); err != nil {
					t.Fatal(err)
				}
			}
			build(t, tc.want)
		})
	}
	if err := os.WriteFile(filepath.Join(dir, "Proof/Examples.lean"), original, 0600); err != nil {
		t.Fatal(err)
	}
	preservation, err := fs.ReadFile(inputs, "Proof/Preservation.lean")
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ name, replacement, want string }{
		{"missing required theorem", "theorem removed_control_progress", "Unknown constant"},
		{"non theorem", "set_option linter.defProp false in\ndef control_does_not_determine_progress", "Required proof is missing or is not a theorem"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			changed := strings.Replace(string(preservation), "theorem control_does_not_determine_progress", tc.replacement, 1)
			if err := os.WriteFile(filepath.Join(dir, "Proof/Preservation.lean"), []byte(changed), 0600); err != nil {
				t.Fatal(err)
			}
			build(t, tc.want)
		})
	}
}
