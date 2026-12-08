// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestRoleChangeAtSecondReceive(t *testing.T) {
	dir := t.TempDir()
	write := func(name, data string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	sender := "session !Bool.!Bool.?Unit.?Unit.end; send false; send true; recv Unit; recv Unit; close; return ();"
	write("sender.koto", sender)
	write("witness.koto", "session !Unit.!Unit.end; send (); send (); close; return ();")
	old := "session ?Bool.?Bool.end; recv Bool as a; recv Bool as b; close; return a || b;"
	write("old.koto", old)
	write("new.koto", "session ?Bool.?Bool.end; recv Bool as a; recv Bool; close; return true;")
	room := write("room.json", `{"format":"koto/link/1","roles":[{"name":"send","source":"sender.koto","peers":["read","read","witness","witness"]},{"name":"read","source":"old.koto","peers":["send","send"]},{"name":"witness","source":"witness.koto","peers":["send","send"]}]}`)
	cut := `{"format":"koto/fifo-cut/1","default_slots":1,"positions":{"send":3,"read":1,"witness":2}}`
	req := `{"format":"koto/role-change/1","role":"read","source":"new.koto","cut":"cut.json","reports":{"send":1}}`
	write("cut.json", cut)
	request := write("change.json", req)
	cert, err := link.PrepareRoleChange(room, request)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ request, cut, diagnostic string }{
		{strings.Replace(req, `"send":1`, `"send":2`, 1), cut, "only 1"},
		{strings.Replace(req, `"send":1`, `"send":-1`, 1), cut, "invalid report"},
		{strings.Replace(req, `"send":1`, `"who":1`, 1), cut, "invalid report"},
		{req, strings.Replace(cut, `"send":3`, `"send":0`, 1), "unreachable cut"},
	} {
		write("cut.json", tc.cut)
		write("change.json", tc.request)
		if _, err := link.PrepareRoleChange(room, request); err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
			t.Fatalf("expected %q, got %v", tc.diagnostic, err)
		}
	}
	write("cut.json", cut)
	write("change.json", req)
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	raw, _, err := verify.RenderRoleChange(t.Context(), cert, room, request)
	if err != nil {
		t.Fatal(err)
	}
	var d struct {
		Accepted bool
		OldPC    int  `json:"old_pc"`
		ResumePC *int `json:"resume_pc"`
		Reports  []struct {
			Sender           string
			RequiredPosition int `json:"required_position"`
			Values           []bool
		}
		Requirements [][]struct {
			Role     string
			Position int
		}
		Counterexample json.RawMessage
	}
	if err := json.Unmarshal(raw, &d); err != nil {
		t.Fatal(err)
	}
	// These source addresses follow the false branch of ordinary Go
	// compilation. Its old compact portable image would resume at 2.
	if !d.Accepted || d.OldPC != 6 || d.ResumePC == nil || *d.ResumePC != 4 || string(d.Counterexample) != "null" ||
		len(d.Reports) != 1 || d.Reports[0].Sender != "send" || d.Reports[0].RequiredPosition != 2 ||
		len(d.Reports[0].Values) != 1 || !d.Reports[0].Values[0] {
		t.Fatalf("unexpected decision at the second receive: %s", raw)
	}
	// With one slot the witness can enqueue its second Unit only after
	// the sender has voted and consumed the first Unit.
	if len(d.Requirements) != 1 || len(d.Requirements[0]) != 2 ||
		d.Requirements[0][0].Role != "send" || d.Requirements[0][0].Position != 2 ||
		d.Requirements[0][1].Role != "witness" || d.Requirements[0][1].Position != 2 {
		t.Fatalf("expected either the sender or the witness to confirm the vote: %s", raw)
	}
	t.Run("portable original", func(t *testing.T) {
		input, err := lang.ReadEndpoint("old.koto", []byte(old))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := input.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		write("old.kir", string(lang.EncodeImage(old, tree.Compact())))
		manifest, err := os.ReadFile(room)
		if err != nil {
			t.Fatal(err)
		}
		portable := write("portable.json", strings.Replace(string(manifest), "old.koto", "old.kir", 1))
		proof, err := link.PrepareRoleChange(portable, request)
		if err != nil {
			t.Fatal(err)
		}
		decision, _, err := verify.RenderRoleChange(t.Context(), proof, portable, request)
		if err != nil {
			t.Fatal(err)
		}
		var at struct {
			Accepted bool
			OldPC    int  `json:"old_pc"`
			ResumePC *int `json:"resume_pc"`
		}
		if err := json.Unmarshal(decision, &at); err != nil {
			t.Fatal(err)
		}
		if !at.Accepted || at.OldPC != 2 || at.ResumePC == nil || *at.ResumePC != 4 {
			t.Fatalf("expected the portable original at 2 and the ordinary candidate at 4: %s", decision)
		}
	})
	// A different sender changes the evidence even with identical focus files.
	write("sender.koto", strings.Replace(sender, "send true", "send false", 1))
	if _, _, err := verify.RenderRoleChange(t.Context(), cert, room, request); err == nil || !strings.Contains(err.Error(), "input bytes differ") {
		t.Fatalf("expected peer identity mismatch, got %v", err)
	}
}

func TestRoleChangeDistinguishesCommittedReleases(t *testing.T) {
	dir := t.TempDir()
	files := map[string]string{
		"room.json":   `{"format":"koto/link/1","roles":[{"name":"r","source":"first.koto"}]}`,
		"cut.json":    `{"format":"koto/fifo-cut/1","positions":{"r":2}}`,
		"change.json": `{"format":"koto/role-change/1","role":"r","source":"second.koto","cut":"cut.json"}`,
		"first.koto":  "resource fd x; resource fd y; session none; release x; release y; return ();",
		"second.koto": "resource fd x; resource fd y; session none; release y; release x; return ();",
	}
	for name, data := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	_, err := link.PrepareRoleChange(filepath.Join(dir, "room.json"), filepath.Join(dir, "change.json"))
	if err == nil || !strings.Contains(err.Error(), "committed action 1") {
		t.Fatalf("expected the different first release, got %v", err)
	}
}
