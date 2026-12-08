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
)

func TestBallotPlacements(t *testing.T) {
	dir := filepath.Join("..", "..", "examples", "lobby", "testdata", "ballots")
	got, certificate, err := link.PreparePlacements(t.Context(), filepath.Join(dir, "ring.json"))
	if err != nil {
		t.Fatal(err)
	}
	if len(got.Routes) != 8 || len(got.Allocations) != 8 {
		t.Fatalf("got %d routes and %d allocations", len(got.Routes), len(got.Allocations))
	}
	var wide [8]bool
	for _, row := range got.Allocations {
		if len(row) != len(wide) {
			t.Fatalf("wrong route count in %v", row)
		}
		extra := -1
		for i, width := range row {
			switch width {
			case 1:
			case 5:
				if extra >= 0 || wide[i] {
					t.Fatalf("unexpected second five-slot queue in %v", got.Allocations)
				}
				extra = i
			default:
				t.Fatalf("unexpected queue width in %v", row)
			}
		}
		if extra < 0 {
			t.Fatalf("missing five-slot queue in %v", row)
		}
		wide[extra] = true
	}
	cost, err := os.ReadFile(filepath.Join(dir, "cost.lean"))
	if err != nil {
		t.Fatal(err)
	}
	replayFIFO(t, certificate+strings.TrimPrefix(string(cost), "import Placements\n"))
}

func TestEmptyPlacementFrontiers(t *testing.T) {
	dir := t.TempDir()
	idle := link.Role{Name: "idle", Source: "idle.koto"}
	sender := link.Role{Name: "send", Source: "send.koto", Peers: []*string{&idle.Name}}
	for name, source := range map[string]string{
		idle.Source:   "session none; return true;",
		sender.Source: "session !Bool.end; send true; close; return ();",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	var proofs strings.Builder
	for _, c := range []struct {
		name        string
		roles       []link.Role
		allocations int
		clauses     int
	}{
		{"Idle", []link.Role{idle}, 1, 0},
		{"Unread", []link.Role{sender, idle}, 0, 1},
	} {
		data, err := json.Marshal(link.Manifest{Format: "koto/link/1", Roles: c.roles})
		if err != nil {
			t.Fatal(err)
		}
		path := filepath.Join(dir, c.name+".json")
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
		got, proof, err := link.PreparePlacements(t.Context(), path)
		if err != nil {
			t.Fatal(err)
		}
		if len(got.Allocations) != c.allocations || len(got.Requirements) != c.clauses {
			t.Fatalf("%s: allocations %v, clauses %v", c.name, got.Allocations, got.Requirements)
		}
		if proofs.Len() != 0 {
			proof = strings.TrimPrefix(proof, "import Proof\n")
		}
		proofs.WriteString(strings.ReplaceAll(proof, "Koto.PlacementCertificate", "Koto."+c.name))
	}
	replayFIFO(t, proofs.String())
}
