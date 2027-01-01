// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"strings"
	"testing"
)

// FormatParts lets the formatter tests compare Koto tokens independently
// of Go's import sorting and semicolon insertion, even in untyped drafts.
func FormatParts(t *testing.T, source []byte) ([]byte, string) {
	t.Helper()
	p := newParser("test.koto", bytes.NewReader(source))
	outer, err := p.formatInput(source)
	if err != nil {
		t.Fatal(err)
	}
	if p.goHost == nil {
		return outer, ""
	}
	return outer, p.goHost.Declarations
}

// ClearNamePositions ignores only the token locations changed by formatting.
func (v *Value) ClearNamePositions() {
	v.namePos = nil
	if c := v.choice; c != nil {
		c.test.ClearNamePositions()
		c.yes.ClearNamePositions()
		c.no.ClearNamePositions()
	}
}

func TestHostBlock(t *testing.T) {
	const raw = "`first\n } // {\nlast`"
	const block = `go /* local */ {
	// The closing brace } is data here.
	const text = ` + raw + `
	func keep(v rune)bool{ if v=='}' {return true};return v=='{'}
}`
	const finite = "session ?Bool.end;recv Bool as go; close;return go;"
	const protocol = "protocol P {recv Bool as v; close; return v;}"
	for _, prefix := range []string{finite, memoryRole, protocol} {
		src := []byte(prefix + "\n" + block)
		formatted, err := Format("example.koto", src)
		if err != nil {
			t.Fatal(err)
		}
		again, err := Format("example.koto", formatted)
		if err != nil || !bytes.Equal(formatted, again) || !bytes.Contains(formatted, []byte(raw)) ||
			!bytes.Contains(formatted, []byte("/* local */")) || !bytes.Contains(formatted, []byte("// The closing brace")) {
			t.Fatalf("Go block changed on format: %v\n%s\n%s", err, formatted, again)
		}
	}
	e, err := ReadEndpoint("read.koto", []byte(finite+block))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := e.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	got, err := ReadEndpoint("read.kir", EncodeImage(e.Source, e.Graph(tree)))
	if err != nil || e.GoHost == nil || !strings.Contains(e.GoHost.Declarations, raw) ||
		got.GoHost == nil || got.GoHost.Declarations != e.GoHost.Declarations {
		t.Fatalf("endpoint block: %v\n%+v", err, got.GoHost)
	}
	r := mustRole(t, memoryRole+block)
	role, err := ReadRole("memory.kir", EncodeImage(r.Source, r.Code))
	if err != nil || role == nil || role.Program.GoHost == nil || role.Program.GoHost.Declarations != e.GoHost.Declarations ||
		!SameGraph(role.Code, mustRole(t, memoryRole).Code) {
		t.Fatalf("role block: %v\n%+v", err, role)
	}
	p, err := ReadProtocol("p.koto", []byte(protocol+block))
	if err != nil {
		t.Fatal(err)
	}
	port, err := ReadProtocol("p.kir", p.Image())
	if err != nil || port == nil || port.GoHost == nil || port.GoHost.Declarations != e.GoHost.Declarations {
		t.Fatalf("protocol block: %v\n%+v", err, port)
	}
}

func TestHostBlockSyntax(t *testing.T) {
	const src = "session none;\nreturn ();\n"
	for _, tc := range []struct{ code, message string }{
		{"go {}", "expected Go declarations"},
		{"go { /* } */ }", "expected Go declarations"},
		{"go { func f() {} // }", "unclosed Go block"},
		{"go {\n//line spec:abc\nvar n int\n}", "invalid Go block: invalid line number"},
		{"go {\n  /* missing terminator\n}", "test.koto:4:3: invalid Go block: comment not terminated"},
		{"go {\n  const name = `room\n}", "test.koto:4:16: invalid Go block: raw string literal not terminated"},
		{"go {\nfunc f( }", "test.koto:4:"},
		{"go { package demo }", "invalid Go block"},
		{"/* 玩家 */ go { var 名 = ] }", "test.koto:3:23: invalid Go block: expected operand"},
		{"go {\r\n\tvar 名 = § }", "test.koto:4:10: invalid Go block: illegal character"},
		{"go { var 名 = 2 } more", "test.koto:3:18: the Go block must end the source"},
		{"go { func f() {} } go { type A int }", "must end the source"},
		{"go { type T int } return ();", "must end the source"},
	} {
		_, err := Format("test.koto", []byte(src+tc.code))
		if err == nil || !strings.Contains(err.Error(), tc.message) {
			t.Errorf("%q: want %q, got %v", tc.code, tc.message, err)
		}
	}
}

func TestHostBlockFooter(t *testing.T) {
	// Outside the braces these are ordinary Koto comments.
	const footer = "} // room\n//line spec:abc\n/*line spec:abc*/\n"
	const source = "session none; return ();\ngo { type Host struct{} " + footer
	formatted, err := Format("room.koto", []byte(source))
	if err != nil || !bytes.HasSuffix(formatted, []byte(footer)) {
		t.Fatalf("footer: %v\n%s", err, formatted)
	}
	again, err := Format("room.koto", formatted)
	if err != nil || !bytes.Equal(formatted, again) {
		t.Fatalf("second pass: %v\n%s", err, again)
	}
	for _, extra := range []string{"go { type B int }", "send false;", ";", "/*"} {
		if _, err := Format("room.koto", []byte(source+extra)); err == nil {
			t.Errorf("admitted %q after Go block", extra)
		}
	}
}
