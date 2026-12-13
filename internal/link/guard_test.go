// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

// Independent truth tables exercise the search even when Lean is absent.
// A zero pivot must leave a witness at the top. A nonzero pivot must
// strictly divide the box at a send that rules out a distinguishing input.
func TestGuardSearch(t *testing.T) {
	var trees [16]*lang.Tree
	receive := func(yes, no *lang.Tree) *lang.Tree {
		return &lang.Tree{Kind: "receive", Action: lang.Action{Kind: "recv", Payload: lang.Bool}, Next: yes, No: no}
	}
	for fn := range trees {
		leaf := func(x int) *lang.Tree {
			return &lang.Tree{Kind: "return", Value: lang.Value{Type: lang.Bool, Bool: fn&(1<<x) != 0}}
		}
		trees[fn] = receive(receive(leaf(3), leaf(1)), receive(leaf(2), leaf(0)))
	}
	for votes := range 4 {
		q := make([][]enqueue, 2)
		for i := range q {
			q[i] = []enqueue{{1, lang.Value{Type: lang.Bool, Bool: votes&(1<<i) != 0}}}
		}
		for low := range 4 {
			for high := range 4 {
				if low&high != low {
					continue
				}
				lo, hi := []int{low & 1, low >> 1}, []int{high & 1, high >> 1}
				for a, old := range trees {
					for b, next := range trees {
						witness := func(mask, conflict int) bool {
							for input := range 4 {
								mismatch := votes ^ input
								if mismatch&mask == 0 && mismatch&conflict == conflict && (a^b)&(1<<input) != 0 {
									return true
								}
							}
							return false
						}
						p, diff := difference(old, next, []int{0, 1}, q, lo, hi)
						if diff != witness(low, 0) || diff && p.position == 0 && !witness(high, 0) ||
							p.position != 0 && (p.position != 1 || hi[p.sender] <= lo[p.sender] || !witness(low, 1<<p.sender)) {
							t.Fatalf("tables %04b/%04b votes %02b interval [%02b,%02b]: pivot %+v, different %v", a, b, votes, low, high, p, diff)
						}
					}
				}
			}
		}
	}
}

func TestDerivedRoleGuard(t *testing.T) {
	dir := t.TempDir()
	write := func(name, body string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	network := write("room.json", `{"format":"koto/link/1","roles":[
		{"name":"left","source":"left.koto","peers":["judge"]},
		{"name":"right","source":"right.koto","peers":["judge"]},
		{"name":"judge","source":"old.koto","peers":["left","right"]}]}`)
	const change = `{"format":"koto/role-change/1","role":"judge","source":"new.koto","cut":"cut.json","derive":true}`
	const body = "session ?Bool.?Bool.end; recv Bool as a; recv Bool as b; close; return "
	write("old.koto", body+"a && b;")
	write("new.koto", body+"true;")
	write("cut.json", `{"format":"koto/fifo-cut/1","default_slots":1,"positions":{}}`)
	for _, side := range []string{"left", "right"} {
		write(side+".koto", "session !Bool.end; send true; close; return ();")
	}
	path := write("change.json", strings.TrimSuffix(change, "}")+`,"reports":{}}`)
	if _, err := PrepareRoleChange(network, path); err == nil || !strings.Contains(err.Error(), "choose derive") {
		t.Fatalf("expected mutually exclusive evidence modes, got %v", err)
	}
	write("change.json", change)
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	for _, tc := range []struct {
		name, candidate string
		vote            bool
		cut, clauses    int
	}{
		{"either", "false", false, 1, 1},
		{"both", "true", true, 1, 2},
		{"early", "true", true, 0, 2},
		{"never", "true", false, 1, 1},
		{"always", "b && a", false, 0, 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write("new.koto", body+tc.candidate+";")
			for _, side := range []string{"left", "right"} {
				write(side+".koto", fmt.Sprintf("session !Bool.end; send %t; close; return ();", tc.vote))
			}
			write("cut.json", fmt.Sprintf(`{"format":"koto/fifo-cut/1","default_slots":1,"positions":{"left":%d,"right":%d}}`, tc.cut, tc.cut))
			proof, err := PrepareRoleChange(network, path)
			if err != nil {
				t.Fatal(err)
			}
			raw, _, err := verify.RenderRoleChange(t.Context(), proof, network, path)
			if err != nil {
				t.Fatal(err)
			}
			var d struct {
				Format       string
				Accepted     bool
				Resume       *int     `json:"resume_pc"`
				OnPass       *int     `json:"on_pass_pc"`
				Publishers   []string `json:"current_publishers"`
				Requirements [][]struct {
					Role     string
					Position int
				}
				Counterexample json.RawMessage
			}
			if err := json.Unmarshal(raw, &d); err != nil {
				t.Fatal(err)
			}
			publishers := []string{"left", "right"}
			if tc.name == "always" || tc.name == "never" {
				publishers = nil
			}
			if d.Format != "koto/role-guard/1" || d.Requirements == nil || len(d.Requirements) != tc.clauses ||
				d.Publishers == nil || !slices.Equal(d.Publishers, publishers) ||
				(d.OnPass != nil) != (tc.name != "never") || d.OnPass != nil && *d.OnPass != 0 ||
				(d.Resume != nil) != d.Accepted || (string(d.Counterexample) == "null") != d.Accepted {
				t.Fatalf("unexpected decision: %s", raw)
			}
			branchPath := write("branches.json", strings.TrimSuffix(change, "}")+`,"branches":true}`)
			program, certificate := branchProof(t, network, branchPath)
			if program.Accepted != d.Accepted || (program.OnPass == nil) != (d.OnPass == nil) {
				t.Fatalf("branches disagree with clauses: %+v vs %s", program, raw)
			}
			// Count 2 includes close. Examine every lower report, every
			// compatible send/close cut and all still possible Boolean replies.
			for left := range 3 {
				for right := range 3 {
					x := map[string]int{"left": left, "right": right}
					got := true
					for _, clause := range d.Requirements {
						hit := false
						for _, lit := range clause {
							if _, ok := x[lit.Role]; !ok || lit.Position != 1 {
								t.Fatalf("bad threshold %+v", lit)
							}
							hit = hit || x[lit.Role] >= lit.Position
						}
						got = got && hit
					}
					want := true
					for l := left; l <= 2; l++ {
						for r := right; r <= 2; r++ {
							for v := range 4 {
								a, b := v&1 != 0, v&2 != 0
								if l > 0 && a != tc.vote || r > 0 && b != tc.vote {
									continue
								}
								if tc.candidate != "b && a" && (a && b) != (tc.candidate == "true") {
									want = false
								}
							}
						}
					}
					if program.allows(x) != want {
						t.Fatalf("report %v: expected %t from branches %+v", x, want, program)
					}
					if got != want || left == tc.cut && right == tc.cut && d.Accepted != want {
						t.Fatalf("report %v: got %v, want %v, result %s", x, got, want, raw)
					}
				}
			}
			if tc.name == "either" {
				empty := strings.Replace(certificate, "=> missing0_1", "=> []", 1)
				if _, _, err := verify.RenderRoleChange(t.Context(), empty, network, branchPath); err == nil || !strings.Contains(err.Error(), "checkedSends") {
					t.Fatalf("expected rejection of the missing witness, got %v", err)
				}
				const start = "def partition : RoleGuard.Plan initial.size := "
				_, after, found := strings.Cut(proof, start)
				line, _, _ := strings.Cut(after, "\n")
				if !found || line == ".clear" {
					t.Fatal("missing split")
				}
				forged := strings.Replace(proof, start+line, start+".clear", 1)
				if _, _, err := verify.RenderRoleChange(t.Context(), forged, network, path); err == nil || !strings.Contains(err.Error(), "partitionChecked") {
					t.Fatalf("expected rejection of a false safe floor, got %v", err)
				}
			}
		})
	}
}
