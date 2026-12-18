// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen_test

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestPortArithmetic(t *testing.T) {
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	// 65537 × 65535 is the largest admitted product. A field stride
	// of 2^32 in a discarded arm passes natural-number bounds alone.
	const cases = `import Proof
open Koto.Port
def top : Word := .pair 65535 (.input 0) (.input 1)
def bad : Word := .choose 1 (.lit 0) (.lit 1) (.field (2^32) 1 (.lit 0))
theorem boundaries :
    top.valid [65537,65535] ∧ top.immediates ∧
    top.eval32 [65536,65534] = some 4294967294 ∧
    (Word.payload 1 3 (.lit 0)).eval32 [] = some 0 ∧
    bad.valid [] ∧ bad.eval [] = 1 ∧ bad.eval32 [] = none ∧
    Choice.operands id [] [.ret 2 bad] [some bad] = false := by decide +kernel
#print axioms boundaries
`
	if _, err := verify.Check(t.Context(), cases); err != nil {
		t.Fatal(err)
	}
}

func TestPortReadback(t *testing.T) {
	const source = `protocol Contest {
  recv Bool as first;
  recv Bool as second;
  send choose[first, false: true, true: false];
  close;
  return second;
}`
	p, err := lang.ReadProtocol("contest.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	b := gogen.Binding{Package: "room", Machine: "Contest", Host: "Host",
		Methods: map[string]string{"recv.Bool": "Read", "send.Bool": "Publish", "close": "Close"}}
	code, err := gogen.GeneratePort(p, b)
	if err != nil {
		t.Fatal(err)
	}
	replace := func(old, new string) []byte {
		t.Helper()
		changed := bytes.Replace(code, []byte(old), []byte(new), 1)
		if bytes.Equal(changed, code) {
			t.Fatalf("missing %q in generated method", old)
		}
		return changed
	}
	if _, err := gogen.RecognizePort(code, p, b); err != nil {
		t.Fatal(err)
	}
	for _, edit := range [][2]string{
		{"input >= 2", "input > 2"},
		{"s.data[1] = input", "s.data[0] = input"},
		{"if err != nil", "if err == nil"},
		{"host.Publish", "host.Other"},
		{"s.position = 1", "s.position = 2"},
		{"fallthrough", "return progress, 0, false, nil"},
		{"v1 := uint32(0)", "v1 := uint32(0)\n\t\ts.position = 1"},
		{"v2 = v0", "v2 = v1"},
		{"return progress, s.data[0], true, nil", "return progress, s.data[0], false, nil"},
	} {
		if _, err := gogen.RecognizePort(replace(edit[0], edit[1]), p, b); err == nil {
			t.Errorf("accepted %q in place of %q", edit[1], edit[0])
		}
	}
	t.Run("registers", func(t *testing.T) {
		if _, err := verify.InspectToolchain(t.Context()); err != nil {
			if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
				t.Fatal(err)
			}
			t.Skip(err)
		}
		dir := t.TempDir()
		for file, data := range map[string]string{
			"go.mod": "module example.org/room\n\ngo 1.27\n",
			"host.go": `package room
type Host struct{}
func (*Host) Read() (uint32, uint64, error) { return 0, 1, nil }
func (*Host) Publish(uint32) (uint64, error) { return 1, nil }
func (*Host) Close() (uint64, error) { return 0, nil }
`,
		} {
			if err := os.WriteFile(filepath.Join(dir, file), []byte(data), 0600); err != nil {
				t.Fatal(err)
			}
		}
		// Both cells are initialized and both hold Bool. Bind each proof to
		// its own Go bytes, so a digest mismatch cannot explain rejection.
		check := func(artifact []byte) error {
			t.Helper()
			if _, err := gogen.CheckPortHost(t.Context(), dir, filepath.Join(dir, "contest.go"), artifact, b); err != nil {
				t.Fatal(err)
			}
			recovered, err := gogen.RecognizePort(artifact, p, b)
			if err != nil {
				t.Fatal(err)
			}
			proof := p.MachineCertificate(artifact, []byte(source), recovered)
			_, err = verify.CheckImageSource(t.Context(), proof, artifact, []byte(source))
			return err
		}
		if err := check(code); err != nil {
			t.Fatal(err)
		}
		if err := check(replace("s.data[1] < 1", "s.data[0] < 1")); err == nil || !strings.Contains(err.Error(), "goValues") {
			t.Fatalf("expected rejection of the wrong input to the decision, got %v", err)
		}
	})
}
