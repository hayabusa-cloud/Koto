// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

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

func TestHistoryRelocation(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	source := func(name string) string {
		return filepath.Join("..", "..", "examples", "penalty-kick", "series", name+".koto")
	}
	read := func(file string) []byte {
		t.Helper()
		data, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	role := func(name string) *lang.Role {
		t.Helper()
		r, err := lang.ReadRole(source(name), read(source(name)))
		if err != nil || r == nil {
			t.Fatalf("read %s: %v", name, err)
		}
		return r
	}
	old, next := role("keeper"), role("history")
	image := lang.EncodeImage(next.Source, next.Code)
	newFile := filepath.Join(dir, "detailed.kir")
	if err := os.WriteFile(newFile, image, 0600); err != nil {
		t.Fatal(err)
	}
	table := filepath.Join(dir, "history.json")
	check := func(want string, flags ...string) {
		t.Helper()
		args := append([]string{"relocate", "-history", "-o", table}, flags...)
		out, err := proofCommand(t, binary, args...).CombinedOutput()
		if want == "" && err != nil || want != "" && (err == nil || !bytes.Contains(out, []byte(want))) {
			t.Fatalf("%v: want %q, got %v\n%s", args, want, err, out)
		}
	}
	check("offers differ", source("keeper"), source("striker"))
	check("two recurring roles", source("keeper"), filepath.Join("..", "..", "examples", "branching", "echo.kir"))
	cut := filepath.Join(dir, "cut.lean")
	both := proofCommand(t, binary, "relocate", "-history", "-pc", "0", "-o", cut, source("keeper"), newFile)
	if out, err := both.CombinedOutput(); err == nil || !bytes.Contains(out, []byte("cannot be used with -pc")) {
		t.Fatalf("admitted a cut without a history tag: %v\n%s", err, out)
	}
	check("", source("keeper"), newFile)
	data := read(table)
	var rows [][][]int
	if err := json.Unmarshal(data, &rows); err != nil || len(rows) != len(old.Code) {
		t.Fatalf("table: %s (%v)", data, err)
	}
	// Independently traverse both graphs. Every choice at a receive and
	// both irrelevant bits at a send must preserve the exact address.
	type state struct{ old, tag, next int }
	seen := make(map[state]bool)
	var visit func(state)
	visit = func(s state) {
		if seen[s] {
			return
		}
		seen[s] = true
		if len(rows[s.old]) != 2 || s.tag < 0 || s.tag >= 2 {
			t.Fatalf("expected a single bit at %v: %s", s, data)
		}
		cell := rows[s.old][s.tag]
		if len(cell) != 3 || cell[0] != s.next {
			t.Fatalf("wrong destination at %v: %v", s, cell)
		}
		a, b := old.Code[s.old], next.Code[s.next]
		if a.Kind != b.Kind || a.Action != b.Action {
			t.Fatalf("different offers at %v", s)
		}
		for bit := range 2 {
			i, j := a.Next, b.Next
			if bit == 0 && a.Kind == "receive" {
				i, j = a.No, b.No
			}
			visit(state{i, cell[1+bit], j})
		}
	}
	visit(state{})
	if len(seen) != len(next.Code) {
		t.Fatalf("visited %d pairs, want %d", len(seen), len(next.Code))
	}
	// A changed successor must be rejected by the mathematical checker
	// itself, independently of the CLI's byte comparison.
	proof := string(read(table + ".proof.lean"))
	bad := strings.Replace(proof, "⟨0, 0, 0, []⟩", "⟨0, 1, 0, []⟩", 1)
	if bad == proof {
		t.Fatal("missing initial cell")
	}
	if _, err := verify.RenderRelocationTable(t.Context(), bad, []byte(old.Source), image); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("changed next tag: %v", err)
	}
	if err := os.WriteFile(table, []byte("[]\n"), 0600); err != nil {
		t.Fatal(err)
	}
	check("differs", "-check", source("keeper"), newFile)
	if string(read(table)) != "[]\n" {
		t.Fatal("-check rewrote the changed table")
	}
}
