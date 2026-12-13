// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/verify"
)

type branchDecision struct {
	Format   string
	Accepted bool
	Entry    int
	Rows     []struct {
		Role              string
		Position, Yes, No int
	}
	OnPass *int `json:"on_pass_pc"`
}

func (d branchDecision) allows(counts map[string]int) bool {
	pc := d.Entry
	for pc >= 2 {
		row := d.Rows[pc-2]
		pc = row.No
		if counts[row.Role] >= row.Position {
			pc = row.Yes
		}
	}
	return pc == 1
}

func branchProof(t *testing.T, network, request string) (branchDecision, string) {
	t.Helper()
	proof, err := PrepareRoleChange(network, request)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(proof, "RoleGuard.Plan") || strings.Contains(proof, "def badRows") {
		t.Fatal("branch compilation used the partition search")
	}
	raw, _, err := verify.RenderRoleChange(t.Context(), proof, network, request)
	if err != nil {
		t.Fatal(err)
	}
	var d branchDecision
	if err = json.Unmarshal(raw, &d); err != nil {
		t.Fatal(err)
	}
	if d.Format != "koto/role-branches/1" || d.Rows == nil || d.Entry < 0 || d.Entry >= len(d.Rows)+2 {
		t.Fatalf("bad branch program %s", raw)
	}
	for i, r := range d.Rows {
		if r.Yes < 0 || r.Yes >= i+2 || r.No < 0 || r.No >= i+2 || r.Position <= 0 || r.Role == "" {
			t.Fatalf("invalid branch %d: %+v", i+2, r)
		}
	}
	return d, proof
}

func TestRepeatedSenderBranches(t *testing.T) {
	dir := t.TempDir()
	write := func(name, src string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	network := write("room.json", `{"format":"koto/link/1","roles":[
		{"name":"voter","source":"voter.koto","peers":["judge","judge"]},
		{"name":"judge","source":"old.koto","peers":["voter","voter"]}]}`)
	write("voter.koto", "session !Bool.!Bool.end; send true; send false; close; return ();")
	const pre = "session ?Bool.?Bool.end; recv Bool as a; recv Bool as b; close; return "
	write("old.koto", pre+"a && b;")
	write("new.koto", pre+"false;")
	const request = `{"format":"koto/role-change/1","role":"judge","source":"new.koto","cut":"cut.json","branches":true`
	bad := write("request.json", request+"}")
	if _, err := PrepareRoleChange(network, bad); err == nil || !strings.Contains(err.Error(), "branches requires derive") {
		t.Fatalf("expected an explicit derivation request, got %v", err)
	}
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	path := write("request.json", request+`,"derive":true}`)
	for _, tc := range []struct{ width, held int }{{1, 0}, {2, 0}, {1, 1}} {
		t.Run(fmt.Sprintf("slots%d/held%d", tc.width, tc.held), func(t *testing.T) {
			write("cut.json", fmt.Sprintf(`{"format":"koto/fifo-cut/1","default_slots":%d,
				"positions":{"judge":%d,"voter":%d}}`, tc.width, tc.held, tc.held))
			d, _ := branchProof(t, network, path)
			// At entry a one-slot queue cannot hold the second vote.
			// After one receive the original sender's count still includes the first.
			possible := tc.width+tc.held >= 2
			if d.Accepted || (d.OnPass != nil) != possible || d.allows(map[string]int{"voter": 1}) ||
				d.allows(map[string]int{"voter": 2}) != possible {
				t.Fatalf("wrong second-vote test: %+v", d)
			}
		})
	}
}
