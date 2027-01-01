// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"bytes"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestEndpointInputSelection(t *testing.T) {
	const source = "session none; return true;"
	image := lang.EncodeImage(source, []lang.Instruction{{Kind: "return", Value: lang.Value{Type: lang.Bool, Bool: true}}})
	image = append([]byte(" \t\r\n"), image...)
	for _, path := range []string{"-", "vote.kir"} {
		ep, err := lang.ReadEndpoint(path, image)
		if err != nil || ep.Source != source || len(ep.Image) != 1 {
			t.Fatalf("%s: expected the saved endpoint, got %v", path, err)
		}
		tree, out, err := ep.Check()
		if err != nil || tree == nil || out.Type != lang.Bool || !lang.SameGraph(ep.Graph(tree), ep.Image) {
			t.Fatalf("%s: lost the saved return instruction: %+v, %v", path, out, err)
		}
		if _, err := lang.ReadEndpoint(path, append(image, '[', ']')); err == nil {
			t.Fatalf("%s: accepted a second JSON value", path)
		}
	}
	for _, path := range []string{"-", "vote.koto"} {
		ep, err := lang.ReadEndpoint(path, []byte(source))
		if err != nil || ep.Source != source || ep.Image != nil {
			t.Fatalf("%s: expected endpoint source, got %v", path, err)
		}
		tree, out, err := ep.Check()
		if err != nil || tree != nil || out.Type != lang.Bool || ep.Graph(tree) != nil {
			t.Fatalf("%s: expected a direct return: %+v, %v", path, out, err)
		}
	}
	if _, err := lang.ReadEndpoint("vote.koto", image); err == nil {
		t.Fatal("interpreted an image in a source file")
	}
	if _, err := lang.ReadEndpoint("vote.kir", []byte(source)); err == nil {
		t.Fatal("interpreted source in an image file")
	}
}

// Build a second, noncompact image of a small fixture. Each occurrence
// has a fresh address even when both arms share a source continuation.
func unsharedImage(root *lang.Tree) []lang.Instruction {
	var rows []lang.Instruction
	var emit func(*lang.Tree) int
	emit = func(node *lang.Tree) int {
		pc := len(rows)
		row := lang.Instruction{Kind: node.Kind, Action: node.Action, Value: node.Value}
		rows = append(rows, row)
		if node.Next != nil {
			row.Next = emit(node.Next)
		}
		if node.No != nil {
			row.No = emit(node.No)
		}
		rows[pc] = row
		return pc
	}
	emit(root)
	return rows
}

func TestRoleImageUnicodeEscapes(t *testing.T) {
	const source = "// 🎮 �\nrole Player { session !Bool.repeat; start Play(); state Play() { send true; become Play(); } }"
	r, err := lang.ReadRole("player.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	image := string(lang.EncodeImage(source, r.Code))
	escaped := strings.Replace(image, "🎮 �", `\uD83C\uDFAE \ufffd`, 1)
	if got, err := lang.ReadRole("player.kir", []byte(escaped)); err != nil || got == nil || got.Source != source {
		t.Fatalf("escaped role source: %v", err)
	}
	for _, bad := range []string{`\ud800`, `\uDFFF`, `\uD800\u0041`} {
		invalid := strings.Replace(image, "�", bad, 1)
		if _, err := lang.ReadRole("player.kir", []byte(invalid)); err == nil || !strings.Contains(err.Error(), "surrogate") {
			t.Errorf("role source with %s: %v", bad, err)
		}
	}
}

func TestImageSharedContinuation(t *testing.T) {
	source := "// 雨\nresource fd socket; session ?Bool.!Bool.end; recv Bool as v; send v; close; release socket; return ();"
	p, err := lang.ReadEndpoint("shared.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := p.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	code := tree.Compact()
	if len(unsharedImage(tree)) != 9 || len(code) != 6 || code[code[0].Next].Next != code[code[0].No].Next {
		t.Fatalf("missing shared close/release/return: %+v", code)
	}
	data := lang.EncodeImage(source, code)
	e, err := lang.ReadEndpoint("relocated.kir", data)
	if err != nil || e.Source != source || !lang.SameGraph(code, e.Image) || !bytes.Equal(data, lang.EncodeImage(e.Source, e.Image)) {
		t.Fatalf("round trip: %v", err)
	}
	flat, err := lang.ReadEndpoint("flat.kir", lang.EncodeImage(source, unsharedImage(tree)))
	if err != nil {
		t.Fatal(err)
	}
	compactProof := lang.BranchCertificate(e.Program, tree, out, e.Image)
	flatProof := lang.BranchCertificate(flat.Program, tree, out, flat.Image)
	for _, claim := range []string{"theorem image_minimum", "theorem image_round_trip", "theorem image_quotient"} {
		if !strings.Contains(compactProof, claim) || strings.Contains(flatProof, claim) {
			t.Fatalf("only the shared layout supports %s", claim)
		}
	}
	for pc := range code {
		dst, _, err := e.Relocation(flat, pc)
		if err != nil {
			t.Fatal(err)
		}
		if back, _, err := flat.Relocation(e, dst); err != nil || back != pc {
			t.Fatalf("round trip %d -> %d -> %d: %v", pc, dst, back, err)
		}
	}
	sharedClose := code[code[0].Next].Next
	for _, send := range []int{flat.Image[0].Next, flat.Image[0].No} {
		from := flat.Image[send].Next
		to, _, err := flat.Relocation(e, from)
		if err != nil || to != sharedClose {
			t.Fatalf("close at %d: got %d, %v", from, to, err)
		}
	}
	dup, _, err := e.Relocation(flat, sharedClose)
	if err != nil || dup != flat.Image[flat.Image[0].Next].Next {
		t.Fatalf("expected first equivalent close, got %d, %v", dup, err)
	}
	if _, _, err := e.Relocation(flat, len(code)); err == nil {
		t.Fatal("accepted an absent live address")
	}
	raw, err := lang.ReadEndpoint("shared.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	falseClose := flat.Image[flat.Image[0].No].Next
	if to, _, err := flat.Relocation(raw, falseClose); err != nil || to != sharedClose {
		t.Fatalf("source target should share both closes at %d, got %d: %v", sharedClose, to, err)
	}
	if _, _, err := raw.Relocation(flat, falseClose); err == nil {
		t.Fatalf("accepted unshared address %d in compact source layout of size %d", falseClose, len(code))
	}
	other, err := lang.ReadEndpoint("other.kir", lang.EncodeImage("// alternate source\n"+source, unsharedImage(tree)))
	if err != nil {
		t.Fatal(err)
	}
	if got, _, err := e.Relocation(other, sharedClose); err != nil || got != dup {
		t.Fatalf("comment-only revision: got %d, %v", got, err)
	}
}

func TestEquivalentReceiveRows(t *testing.T) {
	// Both second receives lead to the same close. The explicit branch
	// and the plain receive use different instructions for the same offer.
	const source = `session ?Bool.?Bool.end; recv Bool as left;
if left { recv Bool; close; return (); }
else { recv Bool as extra; close; return (); }`
	e, err := lang.ReadEndpoint("either.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := e.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	code := e.Graph(tree)
	cert := lang.BranchCertificate(e.Program, tree, out, code)
	if !strings.Contains(cert, "theorem image_quotient") {
		t.Fatal("different receive instructions still have distinct source residuals")
	}
	if len(code) != 5 || lang.DistinctRows(code) || strings.Contains(cert, "theorem image_minimum") {
		t.Fatal("the two encodings of the ignored reply must count as one behavior")
	}
}

func TestHistoryDistinguishesValuesFromIrrelevantBits(t *testing.T) {
	const prefix = "session !Unit.?Unit.?Bool.end; send (); recv Unit; recv Bool; close; return "
	old, err := lang.ReadEndpoint("old.koto", []byte(prefix+"true;"))
	if err != nil {
		t.Fatal(err)
	}
	next, err := lang.ReadEndpoint("new.koto", []byte(prefix+"false;"))
	if err != nil {
		t.Fatal(err)
	}
	_, err = old.History(next)
	if err == nil || !strings.Contains(err.Error(), "after [send (), recv Unit, recv Bool, close]") {
		t.Fatalf("a discarded receive needs no input bit, got %v", err)
	}
}

func TestRelocationAcrossSourceRevisions(t *testing.T) {
	image := func(source string, compact bool) lang.Endpoint {
		t.Helper()
		raw, err := lang.ReadEndpoint("role.koto", []byte(source))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := raw.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		code := tree.Compact()
		if !compact {
			code = unsharedImage(tree)
		}
		e, err := lang.ReadEndpoint("role.kir", lang.EncodeImage(source, code))
		if err != nil {
			t.Fatal(err)
		}
		return e
	}
	const entry = "resource buffer payload; session ?Bool.!Bool.end; recv Bool as vote; "
	const arm = "send vote; close; release payload; "
	old := image(entry+arm+"return true;", true)
	revised := image(entry+"if vote { "+arm+"return false; } else { "+arm+"return true; }", false)
	shared := old.Image[old.Image[0].Next].Next
	// Each constant sender shares a path with the echo, on different votes.
	// The constants have no common history at close.
	yes := image(entry+"send true; close; release payload; return true;", true)
	no := image(entry+"send false; close; release payload; return true;", true)
	from := yes.Image[yes.Image[0].Next].Next
	if got, _, err := yes.Relocation(old, from); err != nil || got != shared {
		t.Fatalf("true path to shared close: %d, %v", got, err)
	}
	if got, _, err := old.Relocation(no, shared); err != nil || got != no.Image[no.Image[0].No].Next {
		t.Fatalf("false path from shared close: %d, %v", got, err)
	}
	if _, _, err := yes.Relocation(no, from); err == nil {
		t.Fatal("two moves on different votes do not justify a direct move")
	}
	want := revised.Image[revised.Image[0].No].Next
	if got, _, err := old.Relocation(revised, shared); err != nil || got != want {
		t.Fatalf("only the second path reaches the shared future: got %d, want %d: %v", got, want, err)
	}
	if back, _, err := revised.Relocation(old, want); err != nil || back != shared {
		t.Fatalf("reverse relocation reached %d, want %d: %v", back, shared, err)
	}
	if _, _, err := old.Relocation(revised, 0); err == nil {
		t.Fatal("accepted a revision while the changed result was still possible")
	}
	const receipt = "session ?Bool.end; "
	ignored := image(receipt+"recv Bool; close; return false;", true)
	named := image(receipt+"recv Bool as vote; close; return false;", false)
	for _, sides := range [][2]lang.Endpoint{{ignored, named}, {named, ignored}} {
		if dst, _, err := sides[0].Relocation(sides[1], 0); err != nil || dst != 0 {
			t.Fatalf("binding an unused reply changed the entry: got %d, %v", dst, err)
		}
	}
	depends := image(receipt+"recv Bool as vote; close; return vote;", false)
	// Either side may read the distinguishing bit. If both replies expose
	// a difference, report the true branch first.
	flipped := image(receipt+"recv Bool as vote; close; return !vote;", false)
	for _, sides := range [][2]lang.Endpoint{{ignored, depends}, {depends, ignored}, {depends, flipped}} {
		if _, _, err := sides[0].Relocation(sides[1], 0); err == nil || !strings.Contains(err.Error(), "after [recv true, close]") {
			t.Fatalf("expected a distinguishing true reply for %q and %q: %v", sides[0].Source, sides[1].Source, err)
		}
	}
	// A false reply reaches the sole compatible close in the revised layout.
	if dst, _, err := ignored.Relocation(depends, 1); err != nil || dst != depends.Image[0].No {
		t.Fatalf("ignored receive failed to follow a matching false edge: got %d, %v", dst, err)
	}
	for _, tc := range []struct {
		name, old, revised string
		pc                 int
		diagnostic         string
	}{
		{"past payload", "session !Bool.end; send true; close; return ();", "session !Bool.end; send false; close; return ();", 1, "no common committed path to old address 1"},
		{"current payload", "session !Bool.end; send true; close; return ();", "session !Bool.end; send false; close; return ();", 0, "replacement address 0 diverges immediately"},
		{"future result", "session end; close; return true;", "session end; close; return false;", 0, "replacement address 0 diverges after [close]"},
		{"resource name", "resource fd a; session none; return ();", "resource fd b; session none; return ();", 0, "resource bindings"},
		{"resource kind", "resource fd a; session none; return ();", "resource buffer a; session none; return ();", 0, "resource bindings"},
		{"resource order", "resource fd a; resource fd b; session none; return ();", "resource fd b; resource fd a; session none; return ();", 0, "resource bindings"},
		{"session", "session end; return ();", "session none; return ();", 0, "initial session"},
		{"residual", "resource fd a; session none; return ();", "resource fd a; session none; release a; return ();", 0, "residual"},
		{"result type", "session none; return ();", "session none; return false;", 0, "result type"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, _, err := image(tc.old, false).Relocation(image(tc.revised, false), tc.pc)
			if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
				t.Fatalf("got %v, want %q", err, tc.diagnostic)
			}
		})
	}
}

func TestImportedLayout(t *testing.T) {
	const source = `"session ?Bool.end; recv Bool as x; if x { close; return true; } else { close; return false; }"`
	const graph = `[["branch",4,3],["return",false],["return",true],["close",1],["close",2]]`
	image := `["koto/ir/1",` + source + "," + graph + "]"
	e, role, err := lang.ReadProgram("backward.kir", []byte(image))
	if err != nil || role != nil || len(e.Image) != 5 || e.Image[4].Next != 2 {
		t.Fatalf("backward edge: %v", err)
	}
	for _, tc := range []struct{ from, to, diagnostic string }{
		{`"return",true`, `"return",false`, "differs"},
		{`"branch",4,3`, `"branch",3,4`, "differs"},
		{`"close",1`, `"close",3`, "differs"},
		{`"close",1`, `"close",8`, "successor"},
		{`"close",2]]`, `"close",2],["return",true]]`, "unreachable"},
		{`"return",false`, `"return","false"`, "operands"},
		{`"close",1`, `"close",null`, "successor"},
		{`"branch",4,3`, `"branch",4`, "operands"},
		{`"close",1`, `"release",0,1`, "operands"},
		{`"koto/ir/1"`, `"koto/ir/2"`, "expected one"},
		{`"return",true`, `"yield",true`, "operands"},
		{"else { close;", "else {", "residual"},
	} {
		_, err := lang.ReadEndpoint("bad.kir", []byte(strings.Replace(image, tc.from, tc.to, 1)))
		if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
			t.Errorf("%s -> %s: got %v, want %q", tc.from, tc.to, err, tc.diagnostic)
		}
	}
}

func TestRecurringLayout(t *testing.T) {
	const source = `// Three sends per turn.
role Pulse {
  session !Bool.!Bool.!Bool.repeat;
  start Play();
  state Play() { send true; send false; send true; become Play(); }
}`
	e, role, err := lang.ReadProgram("pulse.koto", []byte(source))
	if err != nil || role == nil || len(role.Code) != 3 || e.Image != nil || e.Source != source {
		t.Fatalf("recurring source: %v", err)
	}
	image := lang.EncodeImage(source, role.Code)
	saved, replay, err := lang.ReadProgram("-", image)
	if err != nil || replay == nil || !replay.Image || !lang.SameGraph(saved.Image, role.Code) {
		t.Fatalf("saved role: %v", err)
	}
	// Swapping rows 1 and 2 preserves the messages, but changes the
	// addresses used to resume a recurring role.
	moved := saved.Image
	moved[1], moved[2] = moved[2], moved[1]
	moved[0].Next, moved[2].Next = 2, 1
	if _, _, err := lang.ReadProgram("-", lang.EncodeImage(source, moved)); err == nil || !strings.Contains(err.Error(), "differs from the recurring role") {
		t.Fatalf("renumbered role: %v", err)
	}
}

func TestImageValueAndResourceOperands(t *testing.T) {
	const source = "resource fd a; resource buffer b; session !Unit.?Unit.?Bool.end; send (); recv Unit; recv Bool; release b; return ();"
	p, err := lang.ReadEndpoint("unit.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := p.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	image := lang.EncodeImage(source, tree.Compact())
	if _, err := lang.ReadEndpoint("unit.kir", image); err != nil {
		t.Fatal(err)
	}
	for _, change := range [][2]string{
		{`"release",1,`, `"release",0,`},
		{`"send",null,`, `"send",false,`},
		{`"recv","Unit",`, `"recv","Bool",`},
	} {
		if _, err := lang.ReadEndpoint("bad.kir", bytes.Replace(image, []byte(change[0]), []byte(change[1]), 1)); err == nil {
			t.Fatalf("accepted %v", change)
		}
	}
}

func TestMovedResourceImage(t *testing.T) {
	const prefix = "resource fd a; resource buffer b; session ?Bool.end; "
	const body = "recv Bool as vote; if vote { release a; release NAME; return vote; } else { release NAME; release a; return vote; }"
	raw := prefix + "let handle = b; " + strings.ReplaceAll(body, "NAME", "handle")
	direct := prefix + strings.ReplaceAll(body, "NAME", "b")
	makeGraph := func(source string) []lang.Instruction {
		t.Helper()
		p, err := lang.ReadEndpoint("roles.koto", []byte(source))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := p.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		return tree.Compact()
	}
	code := makeGraph(raw)
	if !lang.SameGraph(code, makeGraph(direct)) {
		t.Fatal("resource move changed the physical instructions")
	}
	image := string(lang.EncodeImage(raw, code))
	if _, err := lang.ReadEndpoint("moves.kir", []byte(image)); err != nil {
		t.Fatal(err)
	}
	wrong := strings.Replace(image, `"release",1,`, `"release",0,`, 1)
	if _, err := lang.ReadEndpoint("moves.kir", []byte(wrong)); err == nil {
		t.Fatal("accepted an image that releases the wrong physical resource")
	}
}
