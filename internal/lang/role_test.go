// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"os"
	"slices"
	"strings"
	"testing"
)

const memoryRole = `role Memory {
  session ?Bool.!Bool.repeat;
  start Hold(false);
  state Hold(previous: Bool) {
    recv Bool as bit;
    send previous;
    become Hold(bit);
  }
}`

func mustRole(t *testing.T, src string) *Role {
	t.Helper()
	r, err := ReadRole("role.koto", []byte(src))
	if err != nil || r == nil {
		t.Fatalf("role: %v", err)
	}
	return r
}

func TestRoleImage(t *testing.T) {
	r := mustRole(t, memoryRole)
	if r.EntryCount() != 2 || r.WireActions() != 2 || len(r.Code) != 6 {
		t.Fatalf("lost state: %+v", r)
	}
	data := EncodeImage(r.Source, r.Code)
	for _, name := range []string{"role.kir", "-"} {
		got, err := ReadRole(name, data)
		if err != nil || got == nil || !got.Image || !SameGraph(got.Code, r.Code) {
			t.Fatalf("read %s: %v", name, err)
		}
	}
	bad := slices.Clone(r.Code)
	bad[1].Next = 0
	for _, d := range [][]byte{EncodeImage(r.Source, bad), EncodeImage(r.Source, append(r.Code, r.Code[0])), append(data, '0')} {
		if _, err := ReadRole("r.kir", d); err == nil {
			t.Fatalf("accepted altered graph: %s", d)
		}
	}
	formatted, err := Format("memory.koto", []byte("// A turn.\n"+memoryRole))
	if err != nil || string(formatted) != "// A turn.\n"+memoryRole+"\n" {
		t.Fatalf("format: %v\n%s", err, formatted)
	}
}

func TestRoleAdmission(t *testing.T) {
	for _, test := range []struct{ from, to, want string }{
		{"?Bool.!Bool.", "", "nonempty"},
		{"send previous;", "", "outstanding"},
		{"send previous;", "recv Bool as b;", "wrong direction"},
		{"send previous;", "send previous; send true;", "complete"},
		{"become Hold(bit);", "become Missing();", "unknown state"},
		{"become Hold(bit);", "become Hold();", "arguments"},
		{"recv Bool", "invariant !previous; recv Bool", "invariant of Hold"},
		{"recv Bool", "invariant previous; recv Bool", "invariant of Hold"},
		{"recv Bool", "invariant bit; recv Bool", "unbound"},
		{"send previous;", "send previous.foo;", "no field"},
		{"recv Bool as bit;", "recv Bool as previous;", "duplicate binding"},
		{"send previous;", "send select(bit, true);", "select needs"},
		{"send previous;", "send call(bit);", "unknown constructor"},
		{"session", "type Team = A | B | C; session", "power of two"},
		{"session", "type Team = A | A; session", "already declared"},
		{"session", "type Team = A | B; fn f(x: Team): Bool = x; session", "returns Team"},
		{"session", "fn bad(x: Bool): Bool = previous; session", "unbound"},
		{"session", "resource buffer bit; session", "already declared"},
		{"state Hold", "state Hold() {recv Bool as x; send x; become Hold();} state Hold", "duplicate state"},
		{"become Hold(bit);", "if true {become Hold(bit);} else {become Hold(bit, bit);}", "arguments"},
		{"session", "type A = (x: Bool, x: Bool); session", "duplicate field"},
		{"session", "type A = (x: Bool); fn f(x: A): Bool = x.unknown; session", "no field"},
		{"?Bool.!Bool.", "?Bool.!Bool.!Bool.", "outstanding"},
	} {
		src := strings.Replace(memoryRole, test.from, test.to, 1)
		if _, err := ReadRole("bad.koto", []byte(src)); err == nil || !strings.Contains(err.Error(), test.want) {
			t.Errorf("replace %q with %q: expected %q, got %v", test.from, test.to, test.want, err)
		}
	}
	for _, body := range []string{
		"send a == X; become S();",
		"send a; become S();",
		"send true; become S(a);",
		"send true; if true {become S();} else {become T(a);}",
		"send true; if true {become S();} else {become T(select(true,a,X));}",
	} {
		src := "role R {type Seat = Red | Blue; type Team = X | Y; session ?Seat.!Bool.repeat; start S(); state S(){ recv Seat as a; " + body + "} state T(t: Team){recv Seat as a; send true; become S();} }"
		if _, err := ReadRole("bad.koto", []byte(src)); err == nil {
			t.Errorf("accepted incompatible type in %s", body)
		}
	}
}

func TestRoleExitAndFrame(t *testing.T) {
	src := `role Door {
	  resource buffer packet;
	  resource fd peer;
	  session ?Bool.repeat;
	  start Active();
	  state Active() {
	    recv Bool as stay;
	    if stay { become Active(); } else { close; release packet; release peer; return (); }
	  }
	}`
	r := mustRole(t, src)
	if len(r.Code) != 5 || r.Code[0].Next != 0 || r.Code[0].No != 1 ||
		r.Code[1].Action.Kind != "close" || r.Code[2].Action.Kind != "release" || r.Code[2].Action.Resource != 0 ||
		r.Code[3].Action.Resource != 1 || r.Code[4].Kind != "return" {
		t.Fatalf("exit: %v", r.Code)
	}
	for _, bad := range []string{
		strings.Replace(src, "release peer;", "", 1),
		strings.Replace(src, "release packet;", "release peer;", 1),
		strings.Replace(src, "become Active();", "release packet; become Active();", 1),
	} {
		if _, err := ReadRole("exit.koto", []byte(bad)); err == nil {
			t.Errorf("accepted resource loss or duplication: %s", bad)
		}
	}
}

func TestBeacon(t *testing.T) {
	src, err := os.ReadFile("../../examples/beacon/referee.koto")
	if err != nil {
		t.Fatal(err)
	}
	r := mustRole(t, string(src))
	fields := r.WireFields()
	if len(fields) != 3 || fields[0].Path != "Event.command" || fields[0].Cases[2] != "Claim" ||
		fields[1].Offset != 2 || fields[1].Send || fields[2].Offset != 3 || !fields[2].Send ||
		fields[2].Cases[3] != "Receipt" {
		t.Fatalf("wire schema: %+v", fields)
	}
	bad := strings.Replace(string(src), "e.seat == Blue", "e.seat == Red", 1)
	if _, err := ReadRole("bad.koto", []byte(bad)); err == nil || !strings.Contains(err.Error(), "winner=Roster(red=") {
		t.Fatalf("missing typed invariant counterexample: %v", err)
	}
	if r.EntryCount() != 6 || r.WireActions() != 5 {
		t.Fatalf("unexpected states or cost: %d/%d", r.EntryCount(), r.WireActions())
	}
	formatted, err := Format("beacon.koto", src)
	if err != nil || !bytes.Equal(formatted, src) {
		t.Fatalf("format: %v\n%s", err, formatted)
	}
	// The two possible winners must remain distinguishable on every retry.
	const (
		join   = 0
		leave  = 1
		claim  = 2
		expire = 3
	)
	const (
		accepted = 0
		refused  = 1
		award    = 2
		receipt  = 3
	)
	pc := 0
	turn := func(cmd, seat, want int) {
		t.Helper()
		for _, b := range []int{cmd >> 1, cmd & 1, seat} {
			row := r.Code[pc]
			if row.Kind != "receive" {
				t.Fatalf("expected input at %d", pc)
			}
			pc = row.No
			if b == 1 {
				pc = row.Next
			}
		}
		got := 0
		for range 2 {
			row := r.Code[pc]
			if row.Action.Kind != "send" {
				t.Fatalf("expected send at %d", pc)
			}
			got *= 2
			if row.Action.Value.Bool {
				got++
			}
			pc = row.Next
		}
		if got != want {
			t.Fatalf("command %d seat %d: got %d, want %d", cmd, seat, got, want)
		}
	}
	for i := range 1000 {
		winner := i % 2
		turn(claim, winner, refused)
		turn(join, 0, accepted)
		turn(join, 1, accepted)
		turn(leave, winner, accepted)
		turn(claim, winner, refused)
		turn(join, winner, accepted)
		turn(claim, winner, award)
		turn(claim, 1-winner, refused)
		turn(claim, winner, receipt)
		turn(expire, 0, accepted)
	}
	if pc != 0 {
		t.Fatalf("expiry failed to reset the round: %d", pc)
	}
}

func TestRoleChange(t *testing.T) {
	old := mustRole(t, memoryRole)
	changed := mustRole(t, strings.Replace(memoryRole, "send previous;", "send true;", 1))
	for pc := range old.Code {
		if _, _, err := old.RoleRelocation(changed, pc); err == nil {
			t.Fatalf("unsound resume at %d", pc)
		}
	}
	inverted := strings.NewReplacer("Hold(false)", "Hold(true)", "send previous;", "send !previous;", "Hold(bit)", "Hold(!bit)").Replace(memoryRole)
	newRole := mustRole(t, inverted)
	for pc := range old.Code {
		if _, _, err := old.RoleRelocation(newRole, pc); err != nil {
			t.Fatal(err)
		}
	}
	sameBits := mustRole(t, strings.NewReplacer("session", "type Seat = Red | Blue; session", "?Bool.", "?Seat.", "recv Bool", "recv Seat", "Hold(bit)", "Hold(bit == Blue)").Replace(memoryRole))
	if _, _, err := old.RoleRelocation(sameBits, -1); err == nil {
		t.Fatal("changed wire schema accepted")
	}
}
