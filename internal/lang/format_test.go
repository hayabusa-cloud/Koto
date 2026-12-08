// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"bytes"
	"reflect"
	"strings"
	"testing"
	"text/scanner"

	"code.hybscloud.com/koto/internal/lang"
)

func TestFormat(t *testing.T) {
	for _, tc := range []struct{ source, want string }{
		{"session none;return( );", "session none;\nreturn ();\n"},
		{"resource buffer session; session ! Bool . ?Unit.end;send true;recv Unit;close;release session;return false;", "resource buffer session;\nsession !Bool.?Unit.end;\nsend true;\nrecv Unit;\nclose;\nrelease session;\nreturn false;\n"},
		{"// heading\n\nsession none; // session\nreturn(); // result", "// heading\nsession none; // session\nreturn (); // result\n"},
		{"session/* local */none;/* done */return( /* value */ );", "session /* local */ none; /* done */\nreturn ( /* value */ );\n"},
		{"session none;\n/* next\n * line */\nreturn ();\n", "session none;\n/* next\n * line */\nreturn ();\n"},
		{"\ufeffsession\tnone;\r\nreturn ();\r\n", "session none;\nreturn ();\n"},
		// Formatting does not assert source typing.
		{"session none; close; return();", "session none;\nclose;\nreturn ();\n"},
		{"session ?Bool.end;recv Bool as reply;if reply{return reply;}else{return false;}", "session ?Bool.end;\nrecv Bool as reply;\nif reply {\n  return reply;\n} else {\n  return false;\n}\n"},
		{"session none;let a=!(false||true)&&/* vote */true;return !a;", "session none;\nlet a = !(false || true) && /* vote */ true;\nreturn !a;\n"},
		{"session !Bool.end;send !true!=/* dive */!false;close;return();", "session !Bool.end;\nsend !true != /* dive */ !false;\nclose;\nreturn ();\n"},
	} {
		t.Run(tc.source, func(t *testing.T) {
			got, err := lang.Format("test.koto", []byte(tc.source))
			if err != nil || string(got) != tc.want {
				t.Fatalf("format: %v\ngot  %q\nwant %q", err, got, tc.want)
			}
			checkFormatting(t, []byte(tc.source), got)
		})
	}
	for _, source := range []string{"", "session none;", "session none; return (); /*", "session none; return (\x00);"} {
		out, err := lang.Format("broken.koto", []byte(source))
		if err == nil || out != nil || !strings.Contains(err.Error(), "broken.koto:") {
			t.Fatalf("invalid source produced output: %q, %v", out, err)
		}
	}
}

func checkFormatting(t *testing.T, source, formatted []byte) {
	t.Helper()
	again, err := lang.Format("test.koto", formatted)
	if err != nil || !bytes.Equal(formatted, again) {
		t.Fatalf("format is not idempotent: %v\nfirst %q\nnext  %q", err, formatted, again)
	}
	parse := func(data []byte) lang.Program {
		t.Helper()
		p, err := lang.Parse("test.koto", bytes.NewReader(data))
		if err != nil {
			t.Fatal(err)
		}
		clearPositions(&p)
		return p
	}
	if !reflect.DeepEqual(parse(source), parse(formatted)) {
		t.Fatal("format changed parsed meaning")
	}
	tokens := func(data []byte) []string {
		var s scanner.Scanner
		s.Init(bytes.NewReader(data))
		s.Mode &^= scanner.SkipComments
		var result []string
		for tok := s.Scan(); tok != scanner.EOF; tok = s.Scan() {
			result = append(result, s.TokenText())
		}
		return result
	}
	if !reflect.DeepEqual(tokens(source), tokens(formatted)) {
		t.Fatal("format changed source tokens or comments")
	}
}

func clearPositions(p *lang.Program) {
	p.ResultPosition = scanner.Position{}
	for i := range p.Actions {
		p.Actions[i].Position = scanner.Position{}
	}
	if p.Choice != nil {
		p.Choice.Position = scanner.Position{}
		clearPositions(&p.Choice.Yes)
		clearPositions(&p.Choice.No)
	}
}

func FuzzFormat(f *testing.F) {
	for _, source := range []string{
		"session ?Bool.end; recv Bool as let; let x = !let || let && (false || let); return x;",
		"session none; return ();", "// header\nsession !Bool.end; send true; return false;",
		"resource buffer payload; session ?Unit.end; recv Unit; close; release payload; return ();",
		"session/* first\nsecond */none; /* a */ /* b */ return(// c\n);",
		"session ?Bool.end; recv Bool as x; if x { return x; } else { return false; }",
		"session ?Bool.end; recv Bool as x; if x { if false { return true; } else { return x; } } /* choice */ else { return x; }",
	} {
		f.Add(source)
	}
	f.Fuzz(func(t *testing.T, source string) {
		out, err := lang.Format("fuzz.koto", []byte(source))
		if err != nil {
			return
		}
		checkFormatting(t, []byte(source), out)
	})
}
