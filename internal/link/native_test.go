// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

const contest = "../../examples/framed/testdata/award/round.json"

func TestNativeSpecialization(t *testing.T) {
	b, err := link.PrepareService(contest, "table", "framed", "")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Contains(b.Code, []byte("host.borrow(1, 0)")) || len(b.Inputs) != 4 {
		t.Fatal("missing static borrow or input")
	}
	if bytes.Contains(b.Code, []byte("% 2")) || bytes.Count(b.Code, []byte("if s.data[0] < 1")) != 1 {
		t.Fatal("expected one shared decision")
	}
	requireLinkLean(t)
	check := func(cert string, code []byte, want string) {
		t.Helper()
		_, err := verify.CheckBackend(t.Context(), cert, contest, code)
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), want)) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
	check(b.Proof, b.Code, "")
	// A table can have enough receipts for both players and still lack
	// the control requests needed to stop them. Replay computes the
	// initializer instead of accepting a second copy of its Go source.
	const reserve = "ControlReserve: urex.Resources{Requests: 4}"
	if !bytes.Contains(b.Code, []byte(reserve)) || strings.Contains(b.Proof, reserve) {
		t.Fatal("expected four independently reconstructed control requests")
	}
	under := bytes.Replace(b.Code, []byte(reserve), []byte("ControlReserve: urex.Resources{Requests: 3}"), 1)
	check(b.Proof, under, "native Go command differs")
	check(strings.Replace(b.Proof, "Native.Policy.render true", "Native.Policy.render false", 1), b.Code, "native Go command differs")
	// Even updating the embedded artifact to match the altered Go cannot
	// justify a different decoded call at a well-typed occurrence.
	for _, change := range []struct{ from, to, op, other string }{
		{"host.read(int(s.position) + 1)", "host.read(int(s.position) + 2)", ".read 1,", ".read 2,"},
		{"host.release(0)", "host.release(1)", ".release 0,", ".release 1,"},
	} {
		code := bytes.Replace(b.Code, []byte(change.from), []byte(change.to), 1)
		cert := strings.Replace(b.Proof, change.from, change.to, 1)
		cert = strings.Replace(cert, change.op, change.other, 1)
		check(cert, code, "Native.code (Native.rows")
	}
	check(b.Proof, append(b.Code, '\n'), "native Go command differs")
}

func TestNativeCapacity(t *testing.T) {
	// The original can be returned before the second send. The two
	// possible retries still own separate records at the end.
	dir := t.TempDir()
	for name, s := range map[string]string{
		"pair.json": `{"format":"koto/link/1","roles":[{"name":"x","source":"x.koto","peers":["y","y"]},{"name":"y","source":"y.koto","peers":["x","x"]}]}`,
		"x.koto":    `protocol X { acquire buffer f; send true using f; release f; send false; close; return (); }`,
		"y.koto":    `protocol Y { recv Bool as a; recv Bool as b; close; return b; }`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	path := filepath.Join(dir, "pair.json")
	b, err := link.PrepareService(path, "x", "stream", "")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(b.Proof, "([(1,0)],2,3,3)") || !bytes.Contains(b.Code, []byte("const records = 3")) {
		t.Fatal("incorrect charge after release")
	}
	requireLinkLean(t)
	if _, err := verify.CheckBackend(t.Context(), b.Proof, path, b.Code); err != nil {
		t.Fatal(err)
	}
	under := strings.Replace(b.Proof, "([(1,0)],2,3,3)", "([(1,0)],2,3,2)", 1)
	if _, err := verify.CheckBackend(t.Context(), under, path, b.Code); err == nil || !strings.Contains(err.Error(), "Native.Capacity.config") {
		t.Fatalf("undersized pool: %v", err)
	}
}

func TestNativeService(t *testing.T) {
	for _, name := range []string{"main", "documentation", "_", "bad-name", "for"} {
		if _, err := link.PrepareClient(contest, "table", name); err == nil {
			t.Errorf("accepted portable package %q", name)
		}
		if _, err := link.PrepareService(contest, "table", "stream", name); err == nil {
			t.Errorf("accepted package %q", name)
		}
	}
	b, err := link.PrepareService(contest, "table", "framed", "award")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Contains(b.Code, []byte("package award")) || bytes.Contains(b.Code, []byte("func main(")) {
		t.Fatal("expected an importable service")
	}
	requireLinkLean(t)
	if _, err := verify.CheckBackend(t.Context(), b.Proof, contest, b.Code); err != nil {
		t.Fatal(err)
	}
	peer := func(name string) string {
		var out strings.Builder
		lang.WriteLeanString(&out, name)
		return "some (" + out.String() + ")"
	}
	n, s := peer("north"), peer("south")
	swapped := strings.Replace(b.Proof, n+","+s, s+","+n, 1)
	if _, err := verify.CheckBackend(t.Context(), swapped, contest, b.Code); err == nil || !strings.Contains(err.Error(), "provision") {
		t.Fatalf("swapped addresses: %v", err)
	}
}

func TestNativeScope(t *testing.T) {
	for _, tc := range []struct{ path, role, provider, want string }{
		{contest, "table", "", "-transport"},
		{contest, "nowhere", "stream", "unknown native role"},
		{entry, "player", "stream", "initial buffers require -package"},
	} {
		if _, err := link.PrepareService(tc.path, tc.role, tc.provider, ""); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: %v", tc.want, err)
		}
	}
}

const entry = "../../examples/framed/testdata/entry/room.json"

func TestNativeEntry(t *testing.T) {
	b, err := link.PrepareService(entry, "player", "stream", "player")
	if err != nil {
		t.Fatal(err)
	}
	// A lone send has no preceding acquisition. Both cells exist at
	// position zero. Only the vote's cell is free when reply is acquired.
	for _, want := range []string{"const Recipient = 2", "type Inputs [2]custody.Transfer[uint32]",
		"[2]buffer", "host.sendFrom(0, 0, 1,", "host.dropCell(1)", "host.create(1)",
		"host.give(0, 1, 0)", "host.readInto(0, 1)", "host.take(0, 0)"} {
		if !bytes.Contains(b.Code, []byte(want)) {
			t.Fatalf("missing %s", want)
		}
	}
	if bytes.Contains(b.Code, []byte("host.borrow(")) || strings.Contains(b.Proof, "const Recipient = 2") {
		t.Fatal("expected the checker to reconstruct entry without an implicit borrow")
	}
	requireLinkLean(t)
	if _, err := verify.CheckBackend(t.Context(), b.Proof, entry, b.Code); err != nil {
		t.Fatal(err)
	}
	swapped := bytes.Replace(b.Code, []byte("h.frames[i].word = word"), []byte("h.frames[1-i].word = word"), 1)
	if _, err := verify.CheckBackend(t.Context(), b.Proof, entry, swapped); err == nil || !strings.Contains(err.Error(), "native Go command differs") {
		t.Fatalf("swapped imports: %v", err)
	}
}

func TestNativeTransfer(t *testing.T) {
	const pair = "../../examples/ports/pair.json"
	requireLinkLean(t)
	for _, tc := range []struct{ role, provider, call, other string }{
		{"player", "framed", ".give 1 1 0", ".give 1 0 0"},
		{"court", "stream", ".take 0 0", ".take 1 0"},
	} {
		b, err := link.PrepareService(pair, tc.role, tc.provider, "")
		if err != nil {
			t.Fatal(err)
		}
		if _, err := verify.CheckBackend(t.Context(), b.Proof, pair, b.Code); err != nil {
			t.Fatal(err)
		}
		wrong := strings.Replace(b.Proof, tc.call, tc.other, 1)
		if _, err := verify.CheckBackend(t.Context(), wrong, pair, b.Code); err == nil || !strings.Contains(err.Error(), "Native.code (Native.rows") {
			t.Fatalf("expected rejection of %s, got %v", tc.other, err)
		}
	}
}

func TestNativeBufferLayout(t *testing.T) {
	dir := t.TempDir()
	for name, body := range map[string]string{
		"pair.json": `{"format":"koto/link/1","roles":[{"name":"x","source":"x.koto","peers":["y","y","y","y","y"]},{"name":"y","source":"y.koto","peers":["x","x","x","x","x"]}]}`,
		"x.koto": `protocol X {
			acquire buffer draft; send true using draft; release draft;
			acquire buffer a; acquire buffer b; send false using a; delegate a;
			acquire buffer c; delegate b; delegate c; close; return true;
		}`,
		"y.koto": `protocol Y {
			recv Bool as d; recv Bool as f;
			accept buffer a; release a; accept buffer b; release b;
			accept buffer c; release c; close; return f;
		}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	path := filepath.Join(dir, "pair.json")
	x, err := link.PrepareService(path, "x", "framed", "")
	if err != nil {
		t.Fatal(err)
	}
	y, err := link.PrepareService(path, "y", "stream", "")
	if err != nil {
		t.Fatal(err)
	}
	// The draft occupies no cell. Only b overlaps both a and c. All
	// five outgoing receipts keep their original indices.
	for _, want := range []string{"[2]buffer", "host.borrow(1, 0)", "host.sendFrom(1, 1, 0,",
		"host.give(1, 2, 0)", "host.give(1, 3, 1)", "host.give(1, 4, 0)"} {
		if !bytes.Contains(x.Code, []byte(want)) {
			t.Fatalf("sender missing %s", want)
		}
	}
	if !bytes.Contains(y.Code, []byte("[1]buffer")) || bytes.Count(y.Code, []byte("host.take(0, 0)")) != 3 {
		t.Fatal("each release should make the same cell available again")
	}
	requireLinkLean(t)
	if _, err := verify.CheckBackend(t.Context(), x.Proof, path, x.Code); err != nil {
		t.Fatal(err)
	}
	if _, err := verify.CheckBackend(t.Context(), y.Proof, path, y.Code); err != nil {
		t.Fatal(err)
	}
	// Change every occurrence of a consistently. The resulting calls
	// agree on each name and fit the array, but a now aliases live b.
	wrong := strings.NewReplacer(".create 0,.create 1", ".create 1,.create 1",
		".sendFrom 1 1 0", ".sendFrom 1 1 1", ".give 1 2 0", ".give 1 2 1").Replace(x.Proof)
	if _, err := verify.CheckBackend(t.Context(), wrong, path, x.Code); err == nil || !strings.Contains(err.Error(), "Native.Frames.valid") {
		t.Fatalf("overlapping lifetimes: %v", err)
	}
	// Moving b to cell 2 leaves an unused cell between a and b. The
	// largest literal still agrees with the declared array length.
	padded := strings.NewReplacer(".create 1", ".create 2", ".give 1 3 1", ".give 1 3 2",
		"Native.Frames.layout 2", "Native.Frames.layout 3").Replace(x.Proof)
	if _, err := verify.CheckBackend(t.Context(), padded, path, x.Code); err == nil || !strings.Contains(err.Error(), "Native.Frames.valid") {
		t.Fatalf("unused cell: %v", err)
	}
}

func TestNativeReuse(t *testing.T) {
	dir := t.TempDir()
	write := func(name, source string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("pair.json", `{"format":"koto/link/1","roles":[{"name":"x","source":"x.koto","peers":["y","y","y"]},{"name":"y","source":"y.koto","peers":["x","x","x"]}]}`)
	write("y.koto", "protocol Y { recv Bool as a; send a; recv Bool as b; close; return b; }")
	const body = "protocol X { acquire buffer f; send true using f; recv Bool as a using f; send a using f; close; release f; return a; }"
	path := filepath.Join(dir, "pair.json")
	write("x.koto", strings.Replace(body, "buffer", "fd", 1))
	if _, err := link.PrepareService(path, "x", "framed", ""); err == nil || !strings.Contains(err.Error(), "host binding for fd") {
		t.Fatal("implicit descriptor transport", err)
	}
	write("x.koto", body)
	b, err := link.PrepareService(path, "x", "stream", "")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Contains(b.Code, []byte("host.readInto(1, 0)")) || bytes.Count(b.Code, []byte("host.sendFrom(")) != 2 {
		t.Fatal("one buffer should carry all three messages")
	}
	requireLinkLean(t)
	if _, err := verify.CheckBackend(t.Context(), b.Proof, path, b.Code); err != nil {
		t.Fatal(err)
	}
}
