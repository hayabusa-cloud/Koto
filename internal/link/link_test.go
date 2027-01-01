// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestRepeatedRoleSource(t *testing.T) {
	path := filepath.Join(t.TempDir(), "round.json")
	const data = `{"format":"koto/link/1","roles":[
		{"name":"striker","source":"left.koto"},
		{"name":"keeper","source":"right.koto","source":"left.koto"}
	]}`
	if err := os.WriteFile(path, []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := Read(path); err == nil || !strings.Contains(err.Error(), "/roles/1/source") {
		t.Fatalf("ambiguous keeper: %v", err)
	}
}

func TestTrapRound(t *testing.T) {
	const dir = "../../examples/branching"
	for _, pick := range []string{"false", "true"} {
		for _, trap := range []string{"false", "true"} {
			t.Run(pick+"/"+trap, func(t *testing.T) {
				room := t.TempDir()
				for _, name := range []string{"trap.json", "trap.koto", "player.koto", "room.koto"} {
					src, err := os.ReadFile(filepath.Join(dir, name))
					if err != nil {
						t.Fatal(err)
					}
					data := string(src)
					switch name {
					case "player.koto":
						data = strings.Replace(data, "send true;", "send "+pick+";", 1)
					case "room.koto":
						data = strings.Replace(data, "send false;", "send "+trap+";", 1)
					}
					if err := os.WriteFile(filepath.Join(room, name), []byte(data), 0600); err != nil {
						t.Fatal(err)
					}
				}
				path := filepath.Join(room, "trap.json")
				sync, certificate, err := Prepare(path)
				if err != nil {
					t.Fatal(err)
				}
				escaped := pick != trap
				if !strings.Contains(certificate, "theorem frame_source") ||
					len(sync.Messages) != 3 || sync.Messages[0].Sender != "player" ||
					sync.Messages[1].Sender != "room" || sync.Messages[2].Recipient != "player" ||
					sync.Messages[2].Value.Bool != escaped {
					t.Fatalf("incorrect linked round: %+v", sync.Messages)
				}
				fifo, _, err := PrepareFIFO(path)
				if err != nil {
					t.Fatal(err)
				}
				if fifo.Minimum != 1 {
					t.Fatalf("minimum FIFO capacity = %d, want 1", fifo.Minimum)
				}
				for _, roles := range [][]Result{sync.Participants, fifo.Participants} {
					if len(roles) != 3 || roles[0].Value.Bool != escaped || roles[1].Value.Bool != escaped {
						t.Fatalf("judge and player must both return %t: %+v", escaped, roles)
					}
				}
			})
		}
	}
}

func TestWiredPrograms(t *testing.T) {
	for _, tc := range []struct {
		name, left, right, want string
		good                    bool
	}{
		{"false branch", "session !Bool.?Bool.end; send false; recv Bool as answer; close; return answer;", "session ?Bool.!Bool.end; recv Bool as b; if b { send false; close; return false; } else { send true; close; return true; }", "", true},
		{"unit", "session !Unit.end; send (); close; return ();", "session ?Unit.end; recv Unit; close; return ();", "", true},
		{"both receive", "session ?Bool.end; recv Bool; close; return ();", "session ?Bool.end; recv Bool; close; return ();",
			`role "a" action 1 (receive from "b"), role "b" action 1 (receive from "a")`, false},
		{"wire mismatch", "session !Unit.end; send (); close; return ();", "session ?Bool.end; recv Bool; close; return ();", "sent Unit, expected Bool", false},
		{"residual resource", "resource fd file; session none; return true;", "session none; return true;", "owned resources", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			d := t.TempDir()
			roles := []Role{{Name: "a", Source: "a.koto"}, {Name: "b", Source: "b.koto"}}
			for i, src := range []string{tc.left, tc.right} {
				for range strings.Count(src, "!") + strings.Count(src, "?") {
					roles[i].Peers = append(roles[i].Peers, &roles[1-i].Name)
				}
				if err := os.WriteFile(filepath.Join(d, roles[i].Source), []byte(src), 0600); err != nil {
					t.Fatal(err)
				}
			}
			b, err := json.Marshal(Manifest{"koto/link/1", roles})
			if err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(d, "network.json")
			if err := os.WriteFile(path, b, 0600); err != nil {
				t.Fatal(err)
			}
			report, cert, err := Prepare(path)
			if !tc.good {
				if err == nil || !strings.Contains(err.Error(), tc.want) {
					t.Fatalf("got %v, wanted %q", err, tc.want)
				}
				return
			}
			if err != nil || len(report.Participants) != 2 || !strings.Contains(cert, "Link.Run") {
				t.Fatalf("composition: %v, %+v", err, report)
			}
			if tc.name == "false branch" && (!report.Participants[0].Value.Bool || !report.Participants[1].Value.Bool || len(report.Messages) != 2 || report.Messages[0].Value.Bool || !report.Messages[1].Value.Bool) {
				t.Fatal(report)
			}
		})
	}
}
