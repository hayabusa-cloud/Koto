// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package main_test

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestServiceWorkflow(t *testing.T) {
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
	run := func(want string, args ...string) []byte {
		t.Helper()
		out, err := proofCommand(t, bin, args...).CombinedOutput()
		if (err == nil) != (want == "") || !strings.Contains(string(out), want) {
			t.Fatalf("%v: want %q, got %v\n%s", args, want, err, out)
		}
		return out
	}
	const src = `role Lamp {
	   type Response = (lit: Bool, next: Bool);
	   fn turn(on: Bool, press: Bool): Response = Response(on != press, !on);
	   reduce turn(false, true);
	   serve(false, turn) {law light(old, x, r) = r.lit == (old != x);}
	}`
	path := write("lamp.koto", src)
	candidate := write("change.koto", strings.Replace(src, "!on", "on", 1))
	raw := run("", "check", "-json", "-max-silent", "2", "-against", path, candidate)
	var report struct {
		MaxSilent int `json:"max_silent_steps"`
		Service   lang.ServiceReport
		Against   struct {
			SourceSHA256 string `json:"source_sha256"`
		}
		Reductions []string
	}
	if err := json.Unmarshal(raw, &report); err != nil || report.MaxSilent != 2 || report.Service.Cases != 4 || report.Against.SourceSHA256 != verify.Digest([]byte(src)) ||
		len(report.Reductions) != 1 || report.Reductions[0] != "Response(true, false)" {
		t.Fatalf("check: %v\n%s", err, raw)
	}
	goPath := filepath.Join(dir, "lamp_koto.go")
	run("", "compile", "-max-silent", "2", path)
	run("", "check", "-max-silent", "9", "-target", goPath, path)
	run("exceeds -max-silent 1", "check", "-max-silent", "1", "-target", goPath, path)
	before, err := os.ReadFile(goPath)
	if err != nil || !bytes.Contains(before, []byte("func KotoOffer(")) {
		t.Fatalf("default Go output: %v", err)
	}
	write("lamp.koto", strings.Replace(src, "on != press", "on == press", 1))
	run("law light fails: reduce turn(false, false)", "compile", path)
	after, err := os.ReadFile(goPath)
	if err != nil || !bytes.Equal(before, after) {
		t.Fatal("failed compile replaced accepted artifact")
	}
	write("lamp.koto", src)
	write("lamp_koto.go.proof.lean", "stale")
	run("differs from the checked projection", "check", "-target", goPath, path)
	if data, err := os.ReadFile(goPath + ".proof.lean"); err != nil || string(data) != "stale" {
		t.Fatal("check rewrote evidence")
	}
	// Import the reference obligation even if the revised source omits it.
	bare := strings.Replace(src, "{law light(old, x, r) = r.lit == (old != x);}", ";", 1)
	write("change.koto", bare)
	header := filepath.Join(dir, "change_koto.hpp")
	run("", "compile", "-against", path, "-target", "cpp", candidate)
	run("", "check", "-against", path, "-target", header, candidate)
	run("differs from the checked projection", "check", "-target", header, candidate)
	proof, err := os.ReadFile(header + ".proof.lean")
	if err != nil || !bytes.Contains(proof, []byte("theorem conforms")) {
		t.Fatalf("missing reference proof: %v", err)
	}
	if !bytes.Contains(proof, []byte("def Candidate.replay")) || bytes.Contains(proof, []byte("def main")) {
		t.Fatal("revision must be importable beside the original portable certificate")
	}
	write("change.koto", strings.Replace(bare, "on != press", "on == press", 1))
	run("law light fails", "compile", "-against", path, "-target", "cpp", candidate)
	if got, err := os.ReadFile(header + ".proof.lean"); err != nil || !bytes.Equal(got, proof) {
		t.Fatal("failed reference check replaced saved proof")
	}
	run("requires a .ts output", "compile", "-target", "ts", "-o", goPath, path)
	run("unknown target", "compile", "-target", "other", path)
	run("requires -target", "check", "-host", dir, path)
	run("source checks", "check", "-json", "-target", goPath, path)
	run("requires a .koto", "check", "-against", goPath, path)
	run("supply -binding", "compile", "-host", dir, path)
	write("change_koto.go", "package handwritten")
	run("already exists", "compile", candidate)
	// Default portable compilation must leave an installed Go binding intact.
	files := map[string]string{"lamp_koto.go": "package room", "lamp_koto.go.proof.lean": "proof", "lamp_koto.go.json": "record"}
	for file, data := range files {
		write(file, data)
	}
	run("has a host record", "compile", path)
	run("has a host record", "compile", "-o", goPath, path)
	for file, want := range files {
		data, err := os.ReadFile(filepath.Join(dir, file))
		if err != nil || string(data) != want {
			t.Fatalf("changed %s after a refused compile", file)
		}
	}
}

func TestServiceChange(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	write := func(path string, data []byte) {
		t.Helper()
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	reference := filepath.Join("..", "..", "examples", "prize", "north.koto")
	next := filepath.Join(filepath.Dir(reference), "south.koto")
	source := read(reference)
	service, err := lang.ReadRole(next, read(next))
	if err != nil {
		t.Fatal(err)
	}
	image := lang.EncodeImage(service.Source, service.Code)
	candidate := filepath.Join(dir, "south.kir")
	write(candidate, image)
	table := filepath.Join(dir, "resume.json")
	single := filepath.Join(dir, "one.lean")
	run := func(want string, args ...string) {
		t.Helper()
		out, err := proofCommand(t, bin, append([]string{"relocate"}, args...)...).CombinedOutput()
		if (err == nil) != (want == "") || !bytes.Contains(out, []byte(want)) {
			t.Fatalf("%v: want %q, got %v\n%s", args, want, err, out)
		}
	}
	// Every future contains a possible tie, so strict replacement fails.
	run("no common arrival", "-pc", "0", "-o", single, reference, candidate)
	run("cannot be used with -history", "-history", "-against", reference, "-o", table, reference, candidate)
	run("at least one law", "-against", next, "-o", table, reference, candidate)
	run("", "-against", reference, "-o", table, reference, candidate)
	run("", "-check", "-against", reference, "-o", table, reference, candidate)
	var rows []*int
	if err := json.Unmarshal(read(table), &rows); err != nil || len(rows) != len(service.Code) {
		t.Fatalf("resume table: %v, %s", err, read(table))
	}
	for pc, dst := range rows {
		// The tied decision commits to a North win followed by cooldown.
		// Even after the first send, the pending bit alone is insufficient.
		if (dst == nil) != (pc == 2 || pc == 3) {
			t.Fatalf("unexpected transfer at %d: %s", pc, read(table))
		}
	}
	run("", "-against", reference, "-pc", "1", "-o", single, reference, candidate)
	saved := read(single)
	run("service address 2 (pending Award.north=true, Award.south=false with next state rest=true)",
		"-against", reference, "-pc", "2", "-o", single, reference, candidate)
	run("service address 3 (pending Award.south=false with next state rest=true)",
		"-against", reference, "-pc", "3", "-o", single, reference, candidate)
	if !bytes.Equal(saved, read(single)) {
		t.Fatal("refused transfer changed the certificate")
	}
	bad := filepath.Join(dir, "duplicate.koto")
	write(bad, bytes.Replace(read(next), []byte(" && !b.south"), nil, 1))
	run("old service:", "-against", reference, "-o", table, bad, candidate)
	run("law unique fails", "-against", reference, "-o", table, reference, bad)
	proof := string(read(table + ".proof.lean"))
	// Replay independently. A different reference or a mislabeled prefix
	// must fail even when all individual service laws still hold.
	if _, err := verify.VerifyServiceChange(t.Context(), proof, source, image, read(next), false); err == nil || !strings.Contains(err.Error(), "source file differs") {
		t.Fatalf("reference mismatch: %v", err)
	}
	wrong := strings.Replace(proof, ".reading [false] [true]", ".reading [false] [false]", 1)
	if _, err := verify.VerifyServiceChange(t.Context(), wrong, source, image, source, false); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("corrupted input prefix: %v", err)
	}
	write(table, []byte("[0]"))
	run("differs", "-check", "-against", reference, "-o", table, reference, candidate)
	if string(read(table)) != "[0]" {
		t.Fatal("replay changed the supplied table")
	}
}
