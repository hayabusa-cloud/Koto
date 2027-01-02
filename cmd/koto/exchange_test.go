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

func TestNativeExchange(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	read := func(path string) []byte {
		t.Helper()
		b, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	write := func(path string, data []byte) {
		t.Helper()
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	const fixtures = "../../examples/framed/testdata/round/"
	manifest := filepath.Join(dir, "room.json")
	server := filepath.Join(dir, "round.koto")
	player := filepath.Join(dir, "player.koto")
	out := filepath.Join(dir, "owner.go")
	write(manifest, read(fixtures+"room.json"))
	write(server, read("../../examples/execution/round.koto"))
	write(player, read(fixtures+"player.koto"))
	run := func(want string, flags ...string) {
		t.Helper()
		args := []string{"link", "-repeat", "-role", "server", "-package", "game", "-o", out}
		args = append(args, flags...)
		log, err := proofCommand(t, bin, append(args, manifest)...).CombinedOutput()
		if (err == nil) != (want == "") || !bytes.Contains(log, []byte(want)) {
			t.Fatalf("%v: want %q, got %v\n%s", flags, want, err, log)
		}
	}
	run("", "-transport", "framed")
	run("", "-transport", "framed", "-check")
	code, proof := read(out), read(out+".proof.lean")
	if !bytes.Contains(code, []byte("const width = 1")) || !bytes.Contains(code, []byte(`{"player"}`)) {
		t.Fatal("missing compact encoding or peer binding")
	}
	for _, tc := range []struct {
		want  string
		flags string
	}{
		{"expected -repeat", ""},
		{"expected -repeat", "-transport stream -protocol"},
		{"expected -repeat", "-transport framed -fifo"},
		{"expected -transport", "-transport unknown"},
		{"require 1 to 16384", "-transport stream -record-bytes 16385"},
		{"require 1 to 16384", "-transport framed -record-bytes 0"},
	} {
		run(tc.want, strings.Fields(tc.flags)...)
	}
	// Mutating just the generated host must fail independent replay even
	// when all graph instructions remain intact.
	changed := bytes.Replace(code, []byte("!r.Done || !r.Released"), []byte("!r.Done"), 1)
	check := func(data []byte, want string) {
		t.Helper()
		_, err := verify.CheckBackend(t.Context(), string(proof), manifest, data)
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
	check(changed, "generated exchange differs")
	write(player, bytes.Replace(read(player), []byte("start Play(true)"), []byte("start Play(false)"), 1))
	check(code, "input bytes differ")
	write(server, bytes.Replace(read(server), []byte("buffer banner"), []byte("fd banner"), 1))
	run("one optional send buffer", "-transport", "stream")
	if !bytes.Equal(code, read(out)) || !bytes.Equal(proof, read(out+".proof.lean")) {
		t.Fatal("a rejected request replaced a checked service")
	}
}
