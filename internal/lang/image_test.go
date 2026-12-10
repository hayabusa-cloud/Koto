// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"bytes"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestImageSharedContinuation(t *testing.T) {
	source := "// 雨\nresource fd socket; session ?Bool.!Bool.end; recv Bool as v; send v; close; release socket; return ();"
	p, err := lang.Parse("shared.koto", strings.NewReader(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := lang.Elaborate(p)
	if err != nil {
		t.Fatal(err)
	}
	code := tree.Compact()
	if len(tree.Lower()) != 9 || len(code) != 6 || code[code[0].Next].Next != code[code[0].No].Next {
		t.Fatalf("missing shared close/release/return: %+v", code)
	}
	data := lang.EncodeImage(source, code)
	e, err := lang.ReadEndpoint("relocated.kir", data)
	if err != nil || e.Source != source || !lang.SameGraph(code, e.Image) || !bytes.Equal(data, lang.EncodeImage(e.Source, e.Image)) {
		t.Fatalf("round trip: %v", err)
	}
	flat, err := lang.ReadEndpoint("flat.kir", lang.EncodeImage(source, tree.Lower()))
	if err != nil {
		t.Fatal(err)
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
	other, err := lang.ReadEndpoint("other.kir", lang.EncodeImage("// alternate source\n"+source, tree.Lower()))
	if err != nil {
		t.Fatal(err)
	}
	if got, _, err := e.Relocation(other, sharedClose); err != nil || got != dup {
		t.Fatalf("comment-only revision: got %d, %v", got, err)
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
		code := tree.Lower()
		if compact {
			code = tree.Compact()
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
	want := revised.Image[revised.Image[0].No].Next
	if got, _, err := old.Relocation(revised, shared); err != nil || got != want {
		t.Fatalf("only the second path reaches the shared future: got %d, want %d: %v", got, want, err)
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
	if _, _, err := ignored.Relocation(depends, 0); err == nil {
		t.Fatal("a reply can distinguish the future returns")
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
		{"past payload", "session !Bool.end; send true; close; return ();", "session !Bool.end; send false; close; return ();", 1, "common committed path"},
		{"future result", "session end; close; return true;", "session end; close; return false;", 0, "matching continuation"},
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
	e, err := lang.ReadEndpoint("backward.kir", []byte(image))
	if err != nil || len(e.Image) != 5 || e.Image[4].Next != 2 {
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

func TestImageValueAndResourceOperands(t *testing.T) {
	const source = "resource fd a; resource buffer b; session !Unit.?Unit.?Bool.end; send (); recv Unit; recv Bool; release b; return ();"
	p, err := lang.Parse("unit.koto", strings.NewReader(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := lang.Elaborate(p)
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
		p, err := lang.Parse("roles.koto", strings.NewReader(source))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := lang.Elaborate(p)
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
