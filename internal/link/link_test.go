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

func TestWiredPrograms(t *testing.T) {
	for _, tc := range []struct {
		name, left, right, want string
		good                    bool
	}{
		{"false branch", "session !Bool.?Bool.end; send false; recv Bool as answer; close; return answer;", "session ?Bool.!Bool.end; recv Bool as b; if b { send false; close; return false; } else { send true; close; return true; }", "", true},
		{"unit", "session !Unit.end; send (); close; return ();", "session ?Unit.end; recv Unit; close; return ();", "", true},
		{"both receive", "session ?Bool.end; recv Bool; close; return ();", "session ?Bool.end; recv Bool; close; return ();", "no matching rendezvous", false},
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
