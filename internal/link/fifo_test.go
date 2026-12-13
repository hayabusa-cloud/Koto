// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestFIFORing(t *testing.T) {
	path := filepath.Join("..", "..", "examples", "lobby", "testdata", "ballots", "ring.json")
	if _, _, err := link.Prepare(path); err == nil || !strings.Contains(err.Error(), "no matching rendezvous") {
		t.Fatalf("unexpected rendezvous result: %v", err)
	}
	got, certificate, err := link.PrepareFIFO(path)
	if err != nil {
		t.Fatal(err)
	}
	if got.Minimum != 5 || len(got.Participants) != 8 || len(got.Turns) != 96 {
		t.Fatalf("width %d, participants %d, turns %d", got.Minimum, len(got.Participants), len(got.Turns))
	}
	for i, role := range got.Participants {
		previous := (i + 7) % 8
		if role.Value.Type != "Bool" || role.Value.Bool != (previous != 2 && previous != 5) {
			t.Errorf("%s returned %+v", role.Name, role.Value)
		}
	}
	placement, err := os.ReadFile(filepath.Join(filepath.Dir(path), "placement.lean"))
	if err != nil {
		t.Fatal(err)
	}
	replayFIFO(t, certificate+strings.TrimPrefix(string(placement), "import Ballots\n"))
}

// Replay the width-zero certificate and a portable endpoint together in one
// independent Lean build. A vacuous smaller-width bound still needs a proof.
func TestFIFOEdgeCertificates(t *testing.T) {
	dir := t.TempDir()
	write := func(name, contents string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	path := func(roles ...link.Role) string {
		t.Helper()
		data, err := json.Marshal(link.Manifest{Format: "koto/link/1", Roles: roles})
		if err != nil {
			t.Fatal(err)
		}
		return write("network.json", string(data))
	}
	idle := link.Role{Name: "idle", Source: write("idle.koto", "session none; return true;")}
	zero, certificate, err := link.PrepareFIFO(path(idle))
	if err != nil || zero.Minimum != 0 || len(zero.Turns) != 0 || len(zero.Participants) != 1 {
		t.Fatalf("idle room: %+v, %v", zero, err)
	}
	examples, err := filepath.Abs(filepath.Join("..", "..", "examples"))
	if err != nil {
		t.Fatal(err)
	}
	echo := link.Role{Name: "echo", Source: filepath.Join(examples, "branching", "echo.kir")}
	peer := link.Role{Name: "peer", Source: filepath.Join(examples, "lobby", "ready", "role.koto")}
	room, image, err := link.PrepareFIFO(path(echo, peer))
	if err != nil || room.Minimum != 1 || len(room.Turns) != 8 ||
		!strings.Contains(image, "theorem imageRun0") {
		t.Fatalf("portable room: %+v, %v", room, err)
	}
	missing := link.Role{Name: "sender", Source: write("send.koto", "session !Bool.end; send true; close; return ();"), Peers: []*string{&idle.Name}}
	if _, _, err := link.PrepareFIFO(path(missing, idle)); err == nil || !strings.Contains(err.Error(), "undelivered message") {
		t.Fatalf("unread ballot: %v", err)
	}
	other := strings.ReplaceAll(strings.TrimPrefix(image, "import Proof\n"), "Koto.FIFOCertificate", "Koto.PortableEcho")
	replayFIFO(t, certificate+other)
}

func requireLinkLean(t *testing.T) {
	t.Helper()
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
}

func replayFIFO(t *testing.T, certificate string) {
	t.Helper()
	requireLinkLean(t)
	if _, err := verify.Check(t.Context(), certificate); err != nil {
		t.Fatal(err)
	}
}
