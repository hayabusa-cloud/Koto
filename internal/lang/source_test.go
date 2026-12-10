// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestSourceContracts(t *testing.T) {
	cases := []struct {
		name, source       string
		resources, session int
		present            bool
	}{
		{"empty", "session none; return ();", 0, 0, false},
		{"exchange", "resource fd socket; resource buffer data; session !Bool.?Unit.end; send true; recv Unit; close; release data; return false;", 1, 0, false},
		{"residual", "resource buffer data; session !Unit.?Bool.end; send (); return ();", 1, 1, true},
		{"end retained", "session ?Bool.end; recv Bool; return true;", 0, 0, true},
		{"literal names", "resource fd true; resource fd false; session none; let yes = true; let no = false; release true; release false; return yes != no;", 0, 0, false},
		{"comment", "// one endpoint\nsession end; /* close */ close; return ();", 0, 0, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p, err := lang.Parse("test.koto", strings.NewReader(tc.source))
			if err != nil {
				t.Fatal(err)
			}
			r, err := lang.Check(p)
			if err != nil {
				t.Fatal(err)
			}
			if len(r.Resources) != tc.resources || len(r.Session) != tc.session || r.HasSession != tc.present {
				t.Fatalf("wrong residual: %+v", r)
			}
		})
	}
}

func TestRejectedSources(t *testing.T) {
	cases := []struct{ source, diagnostic string }{
		{"", "expected"},
		{"resource file x; session none; return ();", "resource kind"},
		{"resource fd x; resource buffer x; session none; return ();", "duplicate"},
		{"session none; release x; return ();", "unknown resource"},
		{"resource fd x; session none; release x; release x; return ();", "already released"},
		{"resource fd session; session none; let held = session; release session; return ();", "moved to"},
		{"session none; let held = session; return ();", "expected ()"},
		{"session !Bool.end; send (); return ();", "frontier"},
		{"session ?Bool.end; send true; return ();", "frontier"},
		{"session !Unit.end; close; return ();", "end session"},
		{"session none; close; return ();", "end session"},
		{"session end; send false; return ();", "matching session"},
		{"session none; recv Bool; return ();", "matching session"},
		{"session end; return 1;", "expected ()"},
		{"session !Byte.end; return ();", "Unit or Bool"},
		{"session none;", "expected return or if before end of file"},
		{"session none; return (); close;", "after return"},
		{"session none; return (); /*", "comment not terminated"},
	}
	for _, tc := range cases {
		t.Run(tc.source, func(t *testing.T) {
			p, err := lang.Parse("invalid.koto", strings.NewReader(tc.source))
			if err == nil {
				_, err = lang.Check(p)
			}
			if err == nil || !strings.Contains(err.Error(), tc.diagnostic) || !strings.Contains(err.Error(), "invalid.koto:") {
				t.Fatalf("expected located %q error, got %v", tc.diagnostic, err)
			}
		})
	}
}

func FuzzSource(f *testing.F) {
	for _, source := range []string{"session none; return ();", "resource fd x; session !Bool.end; send true; release x; return false;", "session ?Unit.end; recv Unit; close; return ();", "session ?Bool.end; recv Bool as x; if x { return x; } else { return false; }"} {
		f.Add(source)
	}
	f.Fuzz(func(t *testing.T, source string) {
		p, err := lang.Parse("fuzz.koto", strings.NewReader(source))
		if err != nil {
			return
		}
		out, err := lang.Check(p)
		if err != nil {
			return
		}
		if len(out.Resources) > len(p.Resources) || len(out.Session) > len(p.Session) {
			t.Fatal("checker minted obligations")
		}
		if p.Extended() {
			tree, branch, err := lang.Elaborate(p)
			if err != nil {
				t.Fatal(err)
			}
			_ = lang.BranchCertificate(p, tree, branch, tree.Lower())
		} else {
			_ = lang.Certificate(p, out, p.Actions)
		}
	})
}
