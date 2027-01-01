// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestPortComposition(t *testing.T) {
	r, _, err := link.PreparePortCut("../../examples/ports/pair.json", "", 2)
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

// Decode the fields as a host would. Exchange zero and output zero
// must remain distinguishable from absent fields.
func TestPortAddresses(t *testing.T) {
	r, _, err := link.PreparePortCut(portPair, "", 2)
	if err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(r.Steps)
	if err != nil {
		t.Fatal(err)
	}
	var steps []struct {
		Role        string
		Position    int
		PeerCode    *int `json:"peer_code"`
		Exchange    *int
		OutputIndex *int `json:"output_index"`
	}
	if err := json.Unmarshal(data, &steps); err != nil {
		t.Fatal(err)
	}
	for _, s := range steps {
		checkAddress(t, s.Role, s.Position, s.PeerCode, s.Exchange, s.OutputIndex)
	}
}

func checkAddress(t *testing.T, role string, position int, code, exchange, output *int) {
	t.Helper()
	peer, edge := 1, position
	if role == "player" {
		// The player acquires the frame before the first send.
		peer, edge = 2, position-1
	}
	if edge < 0 || edge > 2 {
		if code != nil || exchange != nil {
			t.Fatalf("local step %s[%d] has an address", role, position)
		}
	} else if code == nil || *code != peer || exchange == nil || *exchange != edge {
		t.Fatalf("expected peer %d and exchange %d at %s[%d]", peer, edge, role, position)
	}
	// The player sends, then delegates. The court's reply is its first output.
	switch {
	case role == "player" && (position == 1 || position == 2):
		if output == nil || *output != position-1 {
			t.Fatalf("expected output %d at player[%d]", position-1, position)
		}
	case role == "court" && position == 2:
		if output == nil || *output != 0 {
			t.Fatal("expected output 0 at court[2]")
		}
	case output != nil:
		t.Fatalf("unexpected output %d at %s[%d]", *output, role, position)
	}
}

func TestPortMismatch(t *testing.T) {
	for _, tc := range []struct{ left, right, want string }{
		{"type T=A|B; send A;", "type T=B|A;recv T as x;", "T constructor 1 is A in a and B in b"},
		// Scout has the same rank in both roles. Agreement still covers all moves.
		{
			"type Move=Red|Blue|Scout; type Turn=(move:Move,ready:Bool); type Event=Idle|Play(Turn); send Play(Turn(Scout,true));",
			"type Move=Blue|Red|Scout; type Turn=(move:Move,ready:Bool); type Event=Idle|Play(Turn); recv Event as x;",
			"Event.Play -> Turn.move -> Move constructor 1 is Red in a and Blue in b",
		},
		{"type T=(x:Bool,y:Bool); send T(true,false);", "type T=(x:Bool,z:Bool); recv T as v;", "T field 2 is y in a and z in b"},
		{"type T=A(Bool); send A(true);", "type T=A; recv T as v;", "T.A has type Bool in a and Unit in b"},
		{"type T=A; send A;", "type T=(x:Unit); recv T as v;", "T is a sum in a and a product in b"},
		{"type T=A|B; send A;", "type T=A; recv T as v;", "T has an extra constructor B in a"},
		{"type T=A; send A;", "type T=A|B; recv T as v;", "T has an extra constructor B in b"},
		{"send true;", "recv Unit as x;", "a[0] send.Bool and b[0] recv.Unit disagree"},
		{"type T=A|B; send A;", "type U=A|B; recv U as x;", "a[0] send.T and b[0] recv.U disagree"},
		{"recv Bool as x;", "recv Bool as y;", "blocked by a cycle"},
		{"send true;", "send false;", "blocked by a cycle"},
		{"acquire buffer f;delegate f;", "accept fd g;release g;", "a[1] delegate.f (buffer) and b[0] accept.g (fd) disagree"},
		{"type U=A|B; send true;", "recv Bool as x;", ""},
	} {
		dir := t.TempDir()
		path := filepath.Join(dir, "pair.json")
		writeLog(t, path, `{"format":"koto/link/1","roles":[{"name":"a","source":"a.koto","peers":["b"]},{"name":"b","source":"b.koto","peers":["a"]}]}`)
		writeLog(t, filepath.Join(dir, "a.koto"), "protocol Left {"+tc.left+"close;return ();}")
		writeLog(t, filepath.Join(dir, "b.koto"), "protocol Right {"+tc.right+"close;return ();}")
		_, _, err := link.PreparePortCut(path, "", 0)
		if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
			t.Error(tc, err)
		}
	}
}

func TestPortBlocked(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "roles.json")
	writeLog(t, filepath.Join(dir, "join.koto"), "protocol Join { recv Bool as ready; close; return ready; }")
	writeLog(t, filepath.Join(dir, "table.koto"), "protocol Table { send true; close; return (); }")
	writeLog(t, filepath.Join(dir, "player.koto"), "protocol Player { recv Bool as x; recv Bool as y; close; return y; }")
	for _, tc := range []struct{ roles, want string }{
		// The observer is waiting on the cycle but cannot break it.
		{`{"name":"observer","source":"join.koto","peers":["table"]},
		  {"name":"table","source":"join.koto","peers":["left"]},
		  {"name":"left","source":"join.koto","peers":["right"]},
		  {"name":"right","source":"join.koto","peers":["table"]}`,
			`protocol rendezvous blocked by a cycle
  table[0] recv.Bool waits for left
  left[0] recv.Bool waits for right
  right[0] recv.Bool waits for table`},
		// One exchange succeeds before the player runs out of matching sends.
		{`{"name":"player","source":"player.koto","peers":["table","table"]},
		  {"name":"table","source":"table.koto","peers":["player"]}`,
			`protocol rendezvous blocked
  player[1] recv.Bool waits for table, which has returned`},
	} {
		writeLog(t, path, `{"format":"koto/link/1","roles":[`+tc.roles+`]}`)
		_, proof, err := link.PreparePortCut(path, "", 0)
		if err == nil || err.Error() != tc.want || proof != "" {
			t.Errorf("got %v (proof length %d), want %s", err, len(proof), tc.want)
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
	// The right source resolves beside the manifest even without a staging
	// directory. The changed-byte check below must reopen that same file.
	roles := []link.Role{
		{Name: a, Source: write("left.koto", sender), Peers: []*string{&x, &y}},
		{Name: b, Source: "staging/../right.koto", Peers: []*string{&y, &x}},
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
	// Field names match case-insensitively. Peer values keep their case.
	raw = []byte(strings.Replace(string(raw), `"peers"`, `"Peers"`, 1))
	path := write("room.json", raw)
	report, cert, err := link.PreparePortCut(path, "", 0)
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
	check(strings.Replace(cert, "(3,some 0)", "(3,some 1)", 1), "Target.exchanges")
	check(strings.Replace(cert, "(3,some 0)", "(4,some 0)", 1), "Target.routing")
	check(strings.Replace(cert, "((3,some 0),some 0)", "((3,some 0),some 1)", 1), "Native.outputs")
	swapped := strings.NewReplacer(
		".exchange 0 2", ".exchange 0 3", ".exchange 0 3", ".exchange 0 2",
		".exchange 1 2", ".exchange 1 3", ".exchange 1 3", ".exchange 1 2",
	).Replace(cert)
	check(swapped, "routes ports.length plan = declared")
	// A consistent plan, projection and declaration must still match the
	// actual manifest. Change only the manifest and its byte witness.
	for _, role := range roles {
		slices.Reverse(role.Peers)
	}
	other, err := json.Marshal(link.Manifest{Format: "koto/link/1", Roles: roles})
	if err != nil {
		t.Fatal(err)
	}
	var before, after strings.Builder
	lang.WriteSourceBytes(&before, string(raw))
	lang.WriteSourceBytes(&after, string(other))
	write("room.json", other)
	check(strings.Replace(cert, before.String(), after.String(), 1), "declared peers differ from the manifest")
	write("room.json", raw)
	write("right.koto", append(sender, '\n'))
	check(cert, "protocol input bytes differ")
	write("right.koto", sender)
	write("room.json", append(raw, '\n'))
	check(cert, "protocol manifest bytes differ")
}
