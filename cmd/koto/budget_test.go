// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestRoleBudget(t *testing.T) {
	const end = "close; release key; return ();"
	for _, test := range []struct {
		word, body string
		want       int
	}{
		{"!Bool.", "send true; " + end, 1},
		{"!Bool.", "send true; if false { become Turn(); } else { " + end + " }", 1},
		{"!Bool.", "send true; become Turn();", 2},
		{"?Bool.", "recv Bool as b; " + end, 2},
		{"?Bool.!Bool.", "recv Bool as b; send b; become Turn();", 2},
		{"?Bool.", "recv Bool as b; if b { " + end + " } else { become Turn(); }", 3},
		{"?Bool.", "recv Bool as b; if b { become Turn(); } else { " + end + " }", 3},
	} {
		src := "role Test { resource buffer key; session " + test.word + "repeat; start Turn(); state Turn() {" + test.body + "} }"
		role, err := lang.ReadRole("turn.koto", []byte(src))
		if err != nil || role == nil {
			t.Fatalf("%s: %v", src, err)
		}
		if role.MaxSilent != test.want {
			t.Errorf("%s: got %d, want %d", src, role.MaxSilent, test.want)
		}
	}
}

func TestSilentLimit(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	run := func(want string, args ...string) []byte {
		t.Helper()
		out, err := proofCommand(t, bin, args...).CombinedOutput()
		if (err == nil) != (want == "") || !strings.Contains(string(out), want) {
			t.Fatalf("%v: want %q, got %v\n%s", args, want, err, out)
		}
		return out
	}
	const turn = "../../examples/execution/round.koto"
	run("nonnegative integer", "check", "-max-silent", "-1", turn)
	run("exceeds -max-silent 0", "check", "-max-silent", "0", turn)
	run("requires a recurring role", "check", "-max-silent", "3", "../../examples/branching/echo.koto")
	run("requires a recurring role", "compile", "-max-silent", "3", "-o", filepath.Join(dir, "x.ts"), "../../examples/identity.kir")

	src := filepath.Join(dir, "end.koto")
	if err := os.WriteFile(src, []byte("role End { session !Bool.repeat; start S(); state S() { send true; close; return (); } }"), 0600); err != nil {
		t.Fatal(err)
	}
	run("Starting S takes one reduction before the first poll.", "check", "-max-silent", "0", src)
	if out := run("", "check", "-max-silent", "1", src); !bytes.Contains(out, []byte("maximum consecutive internal reductions = 1")) {
		t.Fatalf("missing single step: %s", out)
	}
	image := filepath.Join(dir, "round.kir")
	target := filepath.Join(dir, "round.ts")
	run("", "ir", "-o", image, turn)
	const why = "exceeds -max-silent 2 (minimum 3)\n  With received bits [true], wire action 2 of the first turn binds the bit, tests it and enters Play."
	run(why, "compile", "-max-silent", "2", "-o", target, image)
	for _, path := range []string{target, target + ".proof.lean"} {
		if _, err := os.Stat(path); !os.IsNotExist(err) {
			t.Fatalf("unexpected output after refusal: %s (%v)", path, err)
		}
	}
	run("", "compile", "-max-silent", "3", "-o", target, image)
	run(why, "check", "-max-silent", "2", "-target", target, image)
	run("", "check", "-target", target, image)
}

func TestSilentExample(t *testing.T) {
	bin := buildCLI(t)
	for _, test := range []struct{ path, fields string }{
		{"../../examples/framed/gate/gate.koto", "Visit.foundKey=true"},
		{"../../examples/beacon/referee.koto", "Event.command[0:1]=[true]"},
	} {
		out, err := proofCommand(t, bin, "check", "-max-silent", "1", test.path).CombinedOutput()
		if err == nil || !strings.HasSuffix(string(out), "\n  Message 1 includes "+test.fields+".\n") {
			t.Errorf("%s: expected just the committed field prefix, got %v\n%s", test.path, err, out)
		}
	}
	src := filepath.Join(t.TempDir(), "turn.koto")
	for _, test := range []struct{ word, body, want string }{
		{"!Bool.!Bool.", "send true; send false; become Turn();",
			"Wire action 2 of the first turn binds the send result and enters Turn."},
		{"?Bool.!Bool.", "recv Bool as b; send b; become Turn();",
			"With received bits [true], wire action 1 of the first turn binds the bit and tests it."},
		{"?Bool.!Bool.?Bool.", `recv Bool as x; send x; recv Bool as y;
			if !x && !y { become Turn(); } else { close; return (); }`,
			"With received bits [false false], wire action 3 of the first turn binds the bit, tests it and enters Turn."},
	} {
		code := "role Test { session " + test.word + "repeat; start Turn(); state Turn() {" + test.body + "} }"
		if err := os.WriteFile(src, []byte(code), 0600); err != nil {
			t.Fatal(err)
		}
		out, err := proofCommand(t, bin, "check", "-max-silent", "1", src).CombinedOutput()
		if err == nil || !strings.Contains(string(out), test.want) {
			t.Errorf("%s: expected %q, got %v\n%s", test.word, test.want, err, out)
		}
	}
}
