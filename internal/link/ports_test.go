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

func TestPortComposition(t *testing.T) {
	r, _, err := link.PreparePorts("../../examples/ports/pair.json", 2)
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 10 || r.Bound != 30 || r.Returns["court"] != 2 || r.Returns["player"] != 2 {
		t.Fatal(r)
	}
	for _, i := range []int{0, 1, 3, 4, 5, 10} {
		if r.Steps[i].Token != 1 {
			t.Fatal(r.Steps[i])
		}
	}
}

func TestPortMismatch(t *testing.T) {
	for _, tc := range []struct{ left, right, want string }{
		{"type T=A|B; send A;", "type T=B|A;recv T as x;", "disagree"},
		{"type T=A|B; type U=Only(T); send Only(A);", "type T=B|A; type U=Only(T);recv U as x;", "disagree"},
		{"recv Bool as x;", "recv Bool as y;", "blocked"},
		{"send true;", "send false;", "blocked"},
		{"acquire buffer f;delegate f;", "accept fd g;release g;", "disagree"},
		{"type U=A|B; send true;", "recv Bool as x;", ""},
	} {
		dir := t.TempDir()
		write := func(name, s string) {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(s), 0600); err != nil {
				t.Fatal(err)
			}
		}
		write("pair.json", `{"format":"koto/link/1","roles":[{"name":"a","source":"a.koto","peers":["b"]},{"name":"b","source":"b.koto","peers":["a"]}]}`)
		write("a.koto", "protocol Left {"+tc.left+"close;return ();}")
		write("b.koto", "protocol Right {"+tc.right+"close;return ();}")
		_, _, err := link.PreparePorts(filepath.Join(dir, "pair.json"), 0)
		if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
			t.Error(tc, err)
		}
	}
}

// Both senders send the same values to both receivers. Swapping the order
// preserves every action, rank, return, cost and set of peers.
func TestPortManifestReplay(t *testing.T) {
	dir := t.TempDir()
	write := func(name string, data []byte) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	sender := []byte("protocol S { send true; send true; close; return (); }")
	receiver, err := lang.ReadProtocol("-", []byte("protocol R { recv Bool as x; recv Bool as y; close; return y; }"))
	if err != nil {
		t.Fatal(err)
	}
	a, b, x, y := "A", "B", "X", "Y"
	roles := []link.Role{
		{Name: a, Source: write("left.koto", sender), Peers: []*string{&x, &y}},
		{Name: b, Source: "right.koto", Peers: []*string{&y, &x}},
		{Name: x, Source: "receiver.kir", Peers: []*string{&a, &b}},
		{Name: y, Source: "receiver.kir", Peers: []*string{&b, &a}},
		{Name: "Observer", Source: "local.koto"},
	}
	write("right.koto", sender)
	write("receiver.kir", receiver.Image())
	write("local.koto", []byte("protocol Local { close; return (); }"))
	raw, err := json.Marshal(link.Manifest{Format: "koto/link/1", Roles: roles})
	if err != nil {
		t.Fatal(err)
	}
	path := write("room.json", raw)
	report, cert, err := link.PreparePorts(path, 0)
	if err != nil {
		t.Fatal(err)
	}
	if report.ManifestSHA256 != verify.Digest(raw) || report.Steps[0].Peer != x || report.Steps[2].Peer != y {
		t.Fatal(report)
	}
	requireLinkLean(t)
	check := func(proof, want string) {
		t.Helper()
		_, err := verify.CheckPortLink(t.Context(), proof, path, "")
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), want)) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
	check(cert, "")
	swapped := strings.NewReplacer(
		".exchange 0 2", ".exchange 0 3", ".exchange 0 3", ".exchange 0 2",
		".exchange 1 2", ".exchange 1 3", ".exchange 1 3", ".exchange 1 2",
	).Replace(cert)
	check(swapped, "routes ports.length plan = declared")
	check(strings.Replace(swapped, "[[2,3],[3,2],[0,1],[1,0],[]]", "[[3,2],[2,3],[1,0],[0,1],[]]", 1),
		"declared peers differ from the manifest")
	write("right.koto", append(sender, '\n'))
	check(cert, "protocol input bytes differ")
	write("right.koto", sender)
	write("room.json", append(raw, '\n'))
	check(cert, "protocol manifest bytes differ")
}
