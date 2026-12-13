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
	// Bring the two generated proofs into one module with imports first.
	const header = "import Proof.RoleNetwork\n"
	proof := header + change + strings.TrimPrefix(schedule, header) + `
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
