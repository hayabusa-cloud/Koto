// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package verify_test

import (
	"os"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestRoleCertificates(t *testing.T) {
	requireLean(t)
	const src = `role Gate {
	  resource buffer ticket;
	  session ?Bool.!Bool.repeat;
	  start Live(false);
	  state Live(used: Bool) {
	    recv Bool as stay;
	    send !used;
	    if stay {become Live(true);} else {close; release ticket; return ();}
	  }
	}`
	r, err := lang.ReadRole("gate.koto", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	image := lang.EncodeImage(src, r.Code)
	if _, err := verify.CheckImageSource(t.Context(), r.Certificate(r.Code, true, false), image, []byte(src)); err != nil {
		t.Fatal(err)
	}
	// A generous upper bound is safe, but it cannot be certified as the minimum.
	for _, claim := range []int{1, 3} {
		altered := *r
		altered.MaxSilent = claim
		if _, err := verify.Check(t.Context(), altered.Certificate(r.Code, false, false)); err == nil || !strings.Contains(err.Error(), "decide") {
			t.Fatalf("expected Lean to reject %d as the minimum, got %v", claim, err)
		}
	}
	bad := slices.Clone(r.Code)
	bad[1].Next = 0 // Reset the ticket after successful use.
	if _, err := verify.Check(t.Context(), r.Certificate(bad, false, false)); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected Lean to reject the altered successor, got %v", err)
	}
	_, cert, err := link.PrepareRecurring("../../examples/penalty-kick/series/series.json")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := verify.Check(t.Context(), cert); err != nil {
		t.Fatal(err)
	}
	// Change a scheduled bit while leaving the sender's offer intact.
	wrong := strings.Replace(cert, ".wire 1 0 (.bool true)", ".wire 1 0 (.bool false)", 1)
	if _, err := verify.Check(t.Context(), wrong); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected Lean to reject the altered shot, got %v", err)
	}
	_, cert, err = r.RoleRelocation(r, -1)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := verify.RenderRelocationTable(t.Context(), cert, []byte(src), []byte(src)); err != nil {
		t.Fatal(err)
	}
	// The initial pair has identical futures, but cannot still be at
	// entry after committing the first receive on both sides.
	wrong = strings.Replace(cert, "some (0, [])", "some (0, [true])", 1)
	if _, err := verify.RenderRelocationTable(t.Context(), wrong, []byte(src), []byte(src)); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected Lean to reject a false arrival, got %v", err)
	}
}

// The scoring keeper takes eight kicks to repeat its address, but the
// four-kick period certified for the compact keeper must still work.
func TestLiveRoleSchedule(t *testing.T) {
	requireLean(t)
	const dir = "../../examples/penalty-kick/series/"
	read := func(file string) (*lang.Role, []byte) {
		t.Helper()
		src, err := os.ReadFile(dir + file)
		if err != nil {
			t.Fatal(err)
		}
		role, err := lang.ReadRole(file, src)
		if err != nil || role == nil {
			t.Fatalf("%s: %v", file, err)
		}
		return role, src
	}
	old, oldSource := read("keeper.koto")
	score, newSource := read("score.koto")
	_, change, err := old.RoleRelocation(score, -1)
	if err != nil {
		t.Fatal(err)
	}
	_, schedule, err := link.PrepareRecurring(dir + "series.json")
	if err != nil {
		t.Fatal(err)
	}
	// Keep the schedule's entire import block ahead of both proofs.
	var imports strings.Builder
	for strings.HasPrefix(schedule, "import ") {
		var line string
		line, schedule, _ = strings.Cut(schedule, "\n")
		imports.WriteString(line + "\n")
	}
	proof := imports.String() + change + schedule + `
-- Move while the keeper is waiting for the first decision.
-- A second request for the old graph is stale.
def script : List Live.Command := [
  .poll ⟨true,false⟩, .poll ⟨false,false⟩, .change (.ofCheck certified),
  .poll ⟨true,true⟩,  .change (.ofCheck certified),
  .poll ⟨true,false⟩, .poll ⟨true,false⟩,
  .poll ⟨true,false⟩, .poll ⟨true,true⟩,
  .poll ⟨true,false⟩, .poll ⟨true,false⟩]

example : Plays Member2.spec Member2.code (Network.project 2 period) script :=
  Member2.live 1 script rfl
example : (Live.drive (Member2.code,0) script).map Prod.snd = some (New.code,4) :=
  by decide +kernel`
	data, err := verify.RenderRelocationTable(t.Context(), proof, oldSource, newSource)
	if err != nil || string(data) != "[0,1,2,3]\n" {
		t.Fatalf("live series: %s (%v)", data, err)
	}
	// Equating the new address with the original cycle entry is unsound.
	wrong := strings.Replace(proof, "some (New.code,4)", "some (New.code,0)", 1)
	if _, err := verify.Check(t.Context(), wrong); err == nil || !strings.Contains(err.Error(), "is false") {
		t.Fatalf("expected Lean to reject a false cycle entry, got %v", err)
	}
}

// The new host remembers whether the first reply was yes. At old PC 2
// either new PC 2 or 4 is reachable, but only PC 2 keeps offering true.
// Before the reply there is no safe move. After yes there is one.
func TestRoleRelocationDomain(t *testing.T) {
	requireLean(t)
	const oldSource = `role Host {
  session ?Bool.!Bool.repeat;
  start Join();
  state Join() {
    recv Bool as ready;
    send true;
    become Play();
  }
  state Play() {
    recv Bool as next;
    send true;
    become Play();
  }
}`
	const newSource = `role Host {
  session ?Bool.!Bool.repeat;
  start Join();
  state Join() {
    recv Bool as ready;
    send true;
    become Play(ready);
  }
  state Play(accepted: Bool) {
    recv Bool as next;
    send accepted;
    become Play(accepted);
  }
}`
	read := func(source string) *lang.Role {
		t.Helper()
		r, err := lang.ReadRole("host.koto", []byte(source))
		if err != nil || r == nil {
			t.Fatalf("read role: %v", err)
		}
		return r
	}
	_, cert, err := read(oldSource).RoleRelocation(read(newSource), -1)
	if err != nil {
		t.Fatal(err)
	}
	render := func(proof string) ([]byte, error) {
		return verify.RenderRelocationTable(t.Context(), proof, []byte(oldSource), []byte(newSource))
	}
	data, err := render(cert)
	if err != nil || string(data) != "[null,1,2,null,5,6]\n" {
		t.Fatalf("mixed relocation: %s (%v)", data, err)
	}

	reject := func(name, changed string) {
		t.Helper()
		if changed == cert {
			t.Fatalf("%s: missing test input", name)
		}
		if _, err := render(changed); err == nil || !strings.Contains(err.Error(), "decide") || !strings.Contains(err.Error(), "is false") {
			t.Fatalf("%s: expected false certificate, got %v", name, err)
		}
	}
	reject("lost safe row", strings.Replace(cert, "some (2, [true, true])", "none", 1))
	// Pair (2,4) still has a failing successor (4,7), but its other
	// branch must be covered too.
	reject("missing alternative", strings.Replace(cert, "(5, 8), ", "", 1))
	// Move all positive pairs to the rejected set. The product is still
	// covered, but the matching cycle has no path to a disagreement.
	reject("circular refusal", strings.NewReplacer(
		"def relation :", "def positive :",
		"def rejected :", "def negative :",
		"def rows :", "def originalRows :",
		"theorem certified", `def relation : Change.Relation := []
def rejected := negative ++ positive
def rows : List Change.Row := List.replicate Old.code.length none
theorem certified`,
	).Replace(cert))
}

func TestReductionByOutput(t *testing.T) {
	requireLean(t)
	const src = `role Lobby {
	  type Group = (a: Bool, b: Bool, c: Bool);
	  type Room = (north: Group, east: Group, south: Group, west: Group);
	  fn admit(g: Group, on: Bool): Group = Group(g.a && on, g.b && on, g.c && on);
	  reduce fn ready(r: Room): Room = Room(admit(r.north, true), admit(r.east, true),
	    admit(r.south, true), admit(r.west, true));
	  reduce fn last(r: Room): Bool = select(r.north.a, r.west.c, r.west.c);
	  session !Bool.repeat;
	  start Round();
	  state Round() {send true; become Round();}
	}`
	r, err := lang.ReadRole("lobby.koto", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	cert := r.Certificate(r.Code, false, false)
	// Each ready bit needs two assignments even though the room has 4096.
	// A slot introduced only by the proposed rewrite must also be tested.
	const checks = `
example : List.zipWith (fun x y => (Reduction.mask 12 x y).count true) before0 after0 =
    List.replicate 12 1 := by decide +kernel
example : Reduction.equalBit 12 (.lit false) (.slot 11) = false := by decide +kernel
`
	if _, err := verify.Check(t.Context(), cert+checks); err != nil {
		t.Fatal(err)
	}
	// Both slots fit the original expansion budget. Only the last one
	// agrees with the decision on inputs where the two players differ.
	bad := strings.Replace(cert, "after1 : List Expr := [(.slot 11)]", "after1 : List Expr := [(.slot 0)]", 1)
	if _, err := verify.Check(t.Context(), bad); err == nil || !strings.Contains(err.Error(), "Reduction.agree") {
		t.Fatalf("wrong player: %v", err)
	}
}

func TestServiceCertificate(t *testing.T) {
	requireLean(t)
	const src = `role Pass {
	  type Turn = (out: Bool, next: Bool);
	  fn step(s: Bool, x: Bool): Turn = Turn(x, s);
	  reduce fn echo(x: Bool): Bool = step(false, x).out;
	  reduce fn yes(x: Bool): Bool = x || !x;
	  serve(false, step) {law exact(s,x,t) = t.out == x;}
	}`
	r, err := lang.ReadRole("pass.koto", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	cert := r.Certificate(r.Code, false, false)
	if _, err := verify.Check(t.Context(), cert); err != nil {
		t.Fatal(err)
	}
	// Both unchanged and simplified outputs must reject altered results. Also
	// check a broken law and a lawful step disconnected from its graph.
	for _, tc := range []struct{ from, to string }{
		{"after0 : List Expr := [(.slot 0)]", "after0 : List Expr := [(.lit true)]"},
		{"after1 : List Expr := [(.lit true)]", "after1 : List Expr := [(.lit false)]"},
		// Still true, still seven nodes, but reads x three times instead of twice.
		{"after1 : List Expr := [(.lit true)]", "after1 : List Expr := [(.ite (.slot 0) (.ite (.slot 0) (.lit true) (.slot 0)) (.lit true))]"},
		{"replies : List Expr := [(.slot 1)]", "replies : List Expr := [(.lit true)]"},
		{"successor : List Expr := [(.slot 0)]", "successor : List Expr := [(.lit false)]"},
	} {
		bad := strings.Replace(cert, tc.from, tc.to, 1)
		if bad == cert {
			t.Fatal("fixture does not contain " + tc.from)
		}
		if _, err := verify.Check(t.Context(), bad); err == nil || !strings.Contains(err.Error(), "error:") {
			t.Fatalf("altered %s: %v", tc.from, err)
		}
	}
}
