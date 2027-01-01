// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"fmt"
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func BenchmarkNestedBooleanWitness(b *testing.B) {
	for _, comparisons := range []int{32, 128, 256} {
		b.Run(fmt.Sprint(comparisons), func(b *testing.B) {
			expr := strings.Repeat("ready != (", comparisons) + "false" + strings.Repeat(")", comparisons)
			source := "session ?Bool.end; recv Bool as ready; close; return " + expr + ";"
			p, err := lang.ReadEndpoint("policy.koto", []byte(source))
			if err != nil {
				b.Fatal(err)
			}
			b.SetBytes(int64(len(p.LeanSurface())))
			b.ReportAllocs()
			for b.Loop() {
				p.LeanSurface()
			}
		})
	}
}

func requireLean(t *testing.T) {
	t.Helper()
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skipf("pinned Lean toolchain unavailable: %v", err)
	}
}

func TestSourceBytes(t *testing.T) {
	requireLean(t)
	input := make([]byte, 16*1024)
	for i := range input {
		input[i] = byte(i)
	}
	var cert strings.Builder
	cert.WriteString("set_option maxRecDepth 16384\ndef witness : ByteArray := ")
	lang.WriteSourceBytes(&cert, string(input))
	cert.WriteString(`
def main (args : List String) : IO Unit := do
  let [original, changed] := args | throw (IO.userError "expected two inputs")
  unless (← IO.FS.readBinFile original) == witness do throw (IO.userError "lost input bytes")
  if (← IO.FS.readBinFile changed) == witness then throw (IO.userError "missed changed byte")
`)
	changed := append([]byte(nil), input...)
	changed[len(changed)-1] ^= 1
	if _, err := verify.CheckImageSource(t.Context(), cert.String(), input, changed); err != nil {
		t.Fatal(err)
	}
}

func TestSurfaceCertificates(t *testing.T) {
	requireLean(t)
	// Check distinct surface forms in one fresh proof project. Each namespace
	// retains the full per-program proof, including source/target execution.
	var certificates strings.Builder
	certificates.WriteString("import Proof\n")
	join, err := os.ReadFile("../../examples/joins/vote.koto")
	if err != nil {
		t.Fatal(err)
	}
	referee, err := os.ReadFile("../../examples/penalty-kick/referee.koto")
	if err != nil {
		t.Fatal(err)
	}
	rounds, forwards := forwardingRounds(16)
	forwarder := "session " + rounds + "end;\n" + forwards + "close; return ();"
	for i, source := range []string{
		string(join),
		string(referee),
		trapSource(t),
		scopedAnswer,
		nestedPrompts,
		savedVote(16),
		forwarder,
		"resource fd a; session none; let (u: Unit, x: fd) = if true { ((), a) } else { ((), a) }; release x; return u;",
		unusedReceiveSource(3),
		unusedReceiveSource(11),
		previewSource(11, "vote10"),
		previewSource(16, "vote15"),
		// Eleven live votes still require an indexed proof after the two
		// unused previews have been erased.
		previewSource(13, "vote2 && vote3 && vote4 && vote5 && vote6 && vote7 && vote8 && vote9 && vote10 && vote11 && vote12"),
		"session ?Unit.!Unit.end; recv Unit as x; send x; close; return x;",
		"session ?Bool.!Bool.end; recv Bool as x; if x { send x; return x; } else { send x; return false; }",
		"session ?Bool.?Bool.!Bool.end; recv Bool as first; recv Bool as second; if second { send first; return first; } else { send second; return first; }",
		"session ?Bool.?Bool.end; recv Bool as x; recv Bool as y; if x { if y { return x; } else { return y; } } else { return y; }",
		"resource buffer b; session ?Bool.end; recv Bool; if true { close; release b; return (); } else { close; release b; return (); }",
		"session ?Bool.end; recv Bool as 返答; return 返答;",
		"session none; if false { return true; } else { if true { return false; } else { return true; } }",
		"session ?Bool.?Bool.!Bool.end; recv Bool as x; recv Bool as y; let vote = x && !y; send vote; close; return vote || y;",
		"session ?Unit.end; recv Unit as x; let next = x; if true { let done = next; return done; } else { return next; }",
		"resource buffer a; resource fd b; session ?Unit.?Bool.!Bool.end; recv Unit; let held = a; recv Bool as reply; let vote = !reply; if vote { let sink = held; send vote; release sink; release b; close; return vote; } else { let sink = b; send vote; release sink; release held; close; return reply; }",
	} {
		p, err := lang.ReadEndpoint("surface.koto", []byte(source))
		if err != nil {
			t.Fatal(err)
		}
		tree, out, err := p.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		certificate := lang.BranchCertificate(p.Program, tree, out, tree.Compact())
		if strings.Contains(source, "shift ") && !strings.Contains(certificate, "theorem frame_refines") {
			t.Fatalf("case %d omitted the proof from the return stack to the graph", i)
		}
		certificate = strings.TrimPrefix(certificate, "import Proof\n")
		certificate = strings.ReplaceAll(certificate, "Koto.BranchCertificate", fmt.Sprintf("Koto.SurfaceCase%d", i))
		certificates.WriteString(certificate)
		fmt.Fprintf(&certificates, `
namespace Koto.SurfaceCase%d
example : Koto.Kernel.ScheduleExact source initial expected program target := schedule_exact
example {events loans h} (plan : Koto.LiveRevision.Plan target events) :
    (∃ c l, Koto.Surface.History loans ⟨source, [], initial⟩ {} events c l ∧
      Koto.Surface.owner c l = h) ↔
    (plan.play slots 0).isSome ∧ Koto.Installed.replay loans ⟨initial.owned, {}⟩ events = some h :=
  source_exact plan
end Koto.SurfaceCase%d
`, i, i)
	}
	// Bypass Go admission. The same pending close permits one resumption,
	// forbids an early exit and rejects a second use even in a dead arm.
	certificates.WriteString(`
namespace Koto.Delimited.Probe
private def stop : Term := .ret (.literal .unit)
private def once (tail : Term) : Term := .resume "r" "k" (.literal .unit) tail
private def pending (clause : Term) : Term :=
  .reset "out" (.shift "x" "k" .unit clause (.seq .close stop)) (.ret (.var "out"))
example : (expand [] (pending (once stop))).isSome = true := by decide
example : frames (pending (once stop)) = some
    (.seq (.define "x" (.literal .unit)) (.seq .close
      (.seq (.define "r" (.literal .unit))
        (.seq (.define "out" (.literal .unit)) (.ret (.var "out")))))) := by rfl
example : (frames (pending (.resume "r" "wrong" (.literal .unit) stop))).isNone = true := by decide
example : (frames (pending (once (once stop)))).isNone = true := by decide
example : (expand [] (pending stop)).isNone = true := by decide
example : (expand [] (pending (.branch (.literal (.bool true)) (once stop)
  (once (.resume "s" "k" (.literal .unit) stop))))).isNone = true := by decide
end Koto.Delimited.Probe

-- The same behavior can have two different receive instructions.
namespace Koto.GraphMinimum.Probe
private def aliases : Branch.Code :=
  [.receive 1 2, .action (.recv .bool) 3, .receive 3 3, .ret .unit]
example : distinct aliases = true := by decide +kernel
example : distinct (aliases.map SharedReceive.discardEqual) = false := by decide +kernel
end Koto.GraphMinimum.Probe

-- The ownership judgment distinguishes the two resources. A numeric
-- release cannot use the same slot to identify both kinds.
namespace Koto.Installed.Probe
private def input : Sequence.State := ⟨[⟨.fd,0⟩,⟨.buffer,0⟩],none⟩
private def both : Branch.Program :=
  .seq (.release ⟨.fd,0⟩) (.seq (.release ⟨.buffer,0⟩) (.pure .unit))
example : Branch.check both input = some ⟨.unit,⟨[],none⟩⟩ := by decide
example : ¬ ∃ slots, fits slots input.owned := by
  rw [fits_iff_distinct (by decide)]
  decide
end Koto.Installed.Probe
`)
	if _, err := verify.Check(t.Context(), certificates.String()); err != nil {
		t.Fatal(err)
	}
	// A false vote must still be sent as false before the two paths rejoin.
	endpoint, err := lang.ReadEndpoint("forward.koto", []byte(forwarder))
	if err != nil {
		t.Fatal(err)
	}
	forwardTree, forwardResult, err := endpoint.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	rows := endpoint.Graph(forwardTree)
	rows[rows[0].No].Action.Value.Bool = true
	wrongSend := lang.BranchCertificate(endpoint.Program, forwardTree, forwardResult, rows)
	if _, err := verify.Check(t.Context(), wrongSend); err == nil || !strings.Contains(err.Error(), "checkAt") {
		t.Fatalf("expected graph rejection for wrong vote, got %v", err)
	}

	// A corrupted specializer can still produce a well-typed tree and matching
	// graph. This certificate must fail specifically at the surface connection.
	p, err := lang.ReadEndpoint("corrupt.koto", []byte("session ?Bool.end; recv Bool as x; return x;"))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := p.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	tree.Next.Value.Bool = false
	certificate := lang.BranchCertificate(p.Program, tree, out, tree.Compact())
	if _, err := verify.Check(t.Context(), certificate); err == nil || !strings.Contains(err.Error(), "specialize source [] = some residual") || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected source-specialization rejection, got %v", err)
	}

	// The specialized tree and graph are valid, but the unselected source arm
	// contains an unbound name. Bypass the Go checker to exercise Lean admission.
	p, err = lang.ReadEndpoint("dead-arm.koto", []byte("session none; if true { return (); } else { return missing; }"))
	if err != nil {
		t.Fatal(err)
	}
	tree = &lang.Tree{Kind: "return", Value: lang.Value{Type: lang.Unit}}
	out = lang.BranchResult{Type: lang.Unit}
	certificate = lang.BranchCertificate(p.Program, tree, out, tree.Compact())
	if _, err := verify.Check(t.Context(), certificate); err == nil || !strings.Contains(err.Error(), "Surface.check source reserved initial") || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected all-arm source rejection, got %v", err)
	}

	// Only the unused definition is ill typed. Keep the good residual and
	// its graph to make sure Lean still checks the authored right-hand side.
	previews := previewSource(16, "()")
	p, err = lang.ReadEndpoint("previews.koto", []byte(previews))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err = p.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	p, err = lang.ReadEndpoint("previews.koto", []byte(strings.Replace(previews, "!x0", "!()", 1)))
	if err != nil {
		t.Fatal(err)
	}
	certificate = lang.BranchCertificate(p.Program, tree, out, tree.Compact())
	if _, err := verify.Check(t.Context(), certificate); err == nil || !strings.Contains(err.Error(), "Surface.check source reserved initial") {
		t.Fatalf("expected original definition to fail admission, got %v", err)
	}

	// Alter only the arguments on the untaken edge after the Go checker ran.
	// The selected tree and all graph operations still agree with the good input.
	const binding = "resource fd a; resource fd b; session none; let (x: fd, y: fd) = if true { (a, b) } else { (b, a) }; release x; release y; return ();"
	p, err = lang.ReadEndpoint("join.koto", []byte(binding))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err = p.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	certificate = lang.BranchCertificate(p.Program, tree, out, tree.Compact())
	aVar, bVar := "(.var "+lang.LeanName("a")+")", "(.var "+lang.LeanName("b")+")"
	bad := strings.Replace(certificate, "["+bVar+", "+aVar+"]", "["+bVar+", "+bVar+"]", 1)
	if bad == certificate {
		t.Fatal("the certificate must retain the untaken argument vector")
	}
	if _, err := verify.Check(t.Context(), bad); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected independent rejection of a duplicated owner, got %v", err)
	}

	// The common Unit argument erases. Its untaken operand still has to typecheck.
	const same = "resource fd a; session none; let (u: Unit, x: fd) = if true { ((), a) } else { ((), a) }; release x; return u;"
	p, err = lang.ReadEndpoint("uniform.koto", []byte(same))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err = p.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	certificate = lang.BranchCertificate(p.Program, tree, out, tree.Compact())
	edge := "[(.literal .unit), " + aVar + "]"
	at := strings.LastIndex(certificate, edge)
	if at < 0 {
		t.Fatal("missing source arguments in the certificate")
	}
	bad = certificate[:at] + strings.Replace(certificate[at:], edge, "[(.literal (.bool false)), "+aVar+"]", 1)
	if _, err := verify.Check(t.Context(), bad); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected rejection of the erased Unit argument, got %v", err)
	}
}
