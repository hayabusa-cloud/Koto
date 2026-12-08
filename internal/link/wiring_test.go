// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// Enumerate bijections independently of augmenting paths and components.
// In every graph through 4 by 4, check feasibility and every possible partner.
func TestAlternatingEdgesAgainstAllMatchings(t *testing.T) {
	for n := 1; n <= 4; n++ {
		var permutations []int
		var enumerate func(int, int, int)
		enumerate = func(i, used, pairs int) {
			if i == n {
				permutations = append(permutations, pairs)
				return
			}
			for j := range n {
				if used&(1<<j) == 0 {
					enumerate(i+1, used|1<<j, pairs|1<<(i*n+j))
				}
			}
		}
		enumerate(0, 0, 0)
		for mask := range 1 << (n * n) {
			edges := make([][]int, n)
			for i := range n {
				for j := range n {
					if mask&(1<<(i*n+j)) != 0 {
						edges[i] = append(edges[i], j)
					}
				}
			}
			want := 0
			for _, p := range permutations {
				if p&mask == p {
					want |= p
				}
			}
			mate, err := matchSlots(edges, make([]slot, n), []Role{{Name: "sender"}})
			if (err == nil) != (want != 0) {
				t.Fatalf("%dx%d graph %x: match %v, feasible edges %x", n, n, mask, err, want)
			}
			if err != nil {
				continue
			}
			ranks := componentRanks(edges, mate)
			got := 0
			for i, candidates := range edges {
				for _, j := range candidates {
					if ranks[i] > ranks[mate[j]] {
						t.Fatalf("decreasing rank at %d -> %d in graph %x", i, j, mask)
					}
					if ranks[i] == ranks[mate[j]] {
						got |= 1 << (i*n + j)
					}
				}
			}
			if want != got {
				t.Fatalf("%dx%d graph %x: permitted edges %x, want %x", n, n, mask, got, want)
			}
		}
	}
}

func TestPartialPeerDeclarations(t *testing.T) {
	const (
		send  = "session !Bool.end; send true; close; return ();"
		recv  = "session ?Bool.end; recv Bool; close; return ();"
		send2 = "session !Bool.!Bool.end; send true; send false; close; return ();"
		recv2 = "session ?Bool.?Bool.end; recv Bool; recv Bool; close; return ();"
	)
	for _, tc := range []struct {
		name     string
		programs []string
		hints    []string // JSON fragments. An empty fragment omits the field.
		want     string
	}{
		{"typed disambiguation", []string{send, "session !Unit.end; send (); close; return ();", "session ?Unit.end; recv Unit; close; return ();", recv}, nil, ""},
		{"repeated peer", []string{send2, recv2}, nil, ""},
		{"pins force residual pair", []string{send, send, recv, recv}, []string{`["c"]`, "", "", ""}, ""},
		{"ambiguous send", []string{send2, recv, recv}, nil, `role "a" action`},
		{"ambiguous receive", []string{send, send, recv2}, nil, `role "c" action`},
		{"incompatible pins", []string{send, send, recv, recv}, []string{`["c"]`, `["c"]`, "", ""}, "no complete peer wiring"},
		{"unequal counts", []string{send2, recv}, nil, "2 sends and 1 receives"},
		{"self only", []string{"session !Bool.?Bool.end; send true; recv Bool; close; return ();"}, nil, "no complete peer wiring"},
		{"empty name", []string{send, recv}, []string{`[""]`, ""}, `invalid peer ""`},
		{"empty vector", []string{send, recv}, []string{`[]`, ""}, "0 peer bindings"},
		{"self hint", []string{send, recv}, []string{`["a"]`, ""}, `invalid peer "a"`},
		{"deadlock after inference", []string{"session ?Bool.!Unit.end; recv Bool; send (); close; return ();", "session ?Unit.!Bool.end; recv Unit; send false; close; return ();"}, nil, "no matching rendezvous"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			roles := make([]map[string]any, len(tc.programs))
			for i, program := range tc.programs {
				name := string(rune('a' + i))
				path := name + ".koto"
				if err := os.WriteFile(filepath.Join(dir, path), []byte(program), 0600); err != nil {
					t.Fatal(err)
				}
				roles[i] = map[string]any{"name": name, "source": path}
				if tc.hints != nil && tc.hints[i] != "" {
					roles[i]["peers"] = json.RawMessage(tc.hints[i])
				}
			}
			data, err := json.Marshal(map[string]any{"format": "koto/link/1", "roles": roles})
			if err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(dir, "network.json")
			if err := os.WriteFile(path, data, 0600); err != nil {
				t.Fatal(err)
			}
			report, cert, err := Prepare(path)
			if tc.want == "" {
				if err != nil || !strings.Contains(cert, "theorem forcedPeers") || !strings.Contains(cert, "theorem feasible") {
					t.Fatalf("missing inferred wiring certificate: %v", err)
				}
				if tc.name == "pins force residual pair" {
					for i, r := range report.Participants {
						want := []int{1}
						if i == 0 {
							want = nil
						}
						if r.Source != roles[i]["source"] || !slices.Equal(r.InferredActions, want) {
							t.Fatalf("wrong source or inferred actions for role %s: %+v", r.Name, r)
						}
					}
				}
			} else if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want %q", err, tc.want)
			}
		})
	}
}
