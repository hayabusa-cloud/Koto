// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"fmt"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestReceivedValueSpecialization(t *testing.T) {
	source := `resource buffer payload;
session ?Bool.!Bool.end;
recv Bool as reply;
if reply { send reply; close; release payload; return reply; }
else { send reply; close; release payload; return reply; }`
	p, err := lang.Parse("branch.koto", strings.NewReader(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := lang.Elaborate(p)
	if err != nil {
		t.Fatal(err)
	}
	if out.Type != lang.Bool || out.HasSession || len(out.Resources) != 0 || tree.Kind != "receive" || !tree.Next.Action.Value.Bool || tree.No.Action.Value.Bool {
		t.Fatalf("wrong specialized meaning: %+v; %+v", tree, out)
	}
	for _, branch := range []struct {
		tree *lang.Tree
		want bool
	}{{tree.Next, true}, {tree.No, false}} {
		for branch.tree.Next != nil {
			branch.tree = branch.tree.Next
		}
		if branch.tree.Value.Bool != branch.want {
			t.Fatal("receive value was lost before return")
		}
	}
	formatted, err := lang.Format("branch.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	again, err := lang.Format("branch.koto", formatted)
	if err != nil || string(formatted) != string(again) || !strings.Contains(string(formatted), "\n  send reply;\n") {
		t.Fatalf("unstable formatting: %v\n%s\n%s", err, formatted, again)
	}
}

func TestBranchRejections(t *testing.T) {
	for _, tc := range []struct{ source, want string }{
		{"resource fd f; session none; let x = f; release f; return ();", "moved to"},
		{"resource fd f; session none; let x = f; let y = f; release y; return ();", "moved to"},
		{"resource fd f; session none; let x = f; let y = x; release x; return ();", "moved to"},
		{"resource fd f; session none; release f; let x = f; release x; return ();", "already released"},
		{"resource fd f; session none; let x = f; return ();", "still owns"},
		{"resource fd f; session none; let x = f; if true { release x; return (); } else { return (); }", "still owns"},
		{"resource fd f; session none; let x = true; let x = f; release x; return ();", "already bound"},
		{"resource fd f; session none; let x = f; release x; let x = true; return x;", "already bound"},
		{"resource fd f; session none; let x = f; let b = !x; release x; return b;", "requires a move or release"},
		{"resource fd f; session none; if true { let x = f; release x; return (); } else { release x; return (); }", "unknown resource"},
		{"session none; return missing;", "unbound value"},
		{"session ?Bool.end; recv Bool as x; if x { close; return (); } else { return (); }", "same result type and residual"},
		{"session ?Bool.end; recv Bool as x; if x { return (); } else { return false; }", "same result type"},
		{"resource buffer b; session ?Bool.end; recv Bool as x; if x { release b; return (); } else { return (); }", "residual"},
		{"session ?Bool.?Bool.end; recv Bool as x; recv Bool as x; return x;", "already bound"},
		{"session ?Unit.end; recv Unit as x; if x { return (); } else { return (); }", "if requires Bool"},
		{"session ?Bool.end; recv Bool as x; if x { return (); }", "else"},
		{"session ?Bool.end; recv Bool as return; return ();", "value name"},
		{"session ?Bool.!Bool.end; recv Bool as x; if x { send true; return (); } else { send (); return (); }", "frontier"},
		{"session none; if true { return (); } else { return false; }", "same result type"},
		{"resource buffer x; session ?Bool.end; recv Bool as x; return x;", "shadows a resource"},
		{"session none; let unused = true || missing; return ();", "unbound value"},
		{"session none; let unused = false && (); return ();", "requires Bool"},
		{"session none; let x = x; return x;", "unbound value"},
		{"session none; let x = true; let x = false; return x;", "already bound"},
		{"session ?Unit.end; let x = (); recv Unit as x; return x;", "already bound"},
		{"resource buffer x; session none; let x = true; return ();", "shadows a resource"},
		{"session none; if true { let x = true; return x; } else { return x; }", "unbound value"},
		{"session none; return true & & false;", "expected"},
		{"session none; return true |/* gap */| false;", "expected"},
	} {
		p, err := lang.Parse("bad.koto", strings.NewReader(tc.source))
		if err == nil {
			_, err = lang.Check(p)
		}
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("%s: want %q; got %v", tc.source, tc.want, err)
		}
	}
}

func TestLocalBooleanPolicy(t *testing.T) {
	source := `session ?Bool.?Bool.?Bool.!Bool.end;
recv Bool as a; recv Bool as b; recv Bool as c;
let ready = !a || b && c;
send ready; return (!a || b) && c;`
	p, err := lang.Parse("policy.koto", strings.NewReader(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := lang.Elaborate(p)
	if err != nil || out.Type != lang.Bool || !out.HasSession || len(out.Session) != 0 {
		t.Fatalf("policy admission: %+v, %v", out, err)
	}
	for bits := range 8 {
		a, b, c := bits&4 != 0, bits&2 != 0, bits&1 != 0
		node := tree
		for _, input := range []bool{a, b, c} {
			if node.Kind != "receive" {
				t.Fatalf("inputs %03b: expected receive, got %s", bits, node.Kind)
			}
			if input {
				node = node.Next
			} else {
				node = node.No
			}
		}
		if node.Kind != "action" || node.Action.Kind != "send" || node.Action.Value != (lang.Value{Type: lang.Bool, Bool: !a || b && c}) {
			t.Fatalf("inputs %03b: wrong send %+v", bits, node)
		}
		if tail := node.Next; tail.Kind != "return" || tail.Value != (lang.Value{Type: lang.Bool, Bool: (!a || b) && c}) {
			t.Fatalf("inputs %03b: wrong return %+v", bits, tail)
		}
	}
}

func TestReturnDiagnostics(t *testing.T) {
	for _, tc := range []struct{ source, position string }{
		{"session none;\nreturn missing;", "2:8"},
		{"session none;\nif false {\n  return missing;\n} else { return (); }", "3:10"},
		{"session none;\nif true { return (); } else {\n  if false { return (); } else {\n    return missing;\n  }\n}", "4:12"},
		{"session none;\nreturn /* comment */\n  missing;", "3:3"},
	} {
		p, err := lang.Parse("result.koto", strings.NewReader(tc.source))
		if err != nil {
			t.Fatal(err)
		}
		_, err = lang.Check(p)
		want := "result.koto:" + tc.position + `: unbound value "missing"`
		if err == nil || err.Error() != want {
			t.Fatalf("want %q; got %v", want, err)
		}
	}
}

func TestNestedBindingsAndBudget(t *testing.T) {
	for _, source := range []string{
		"session ?Unit.!Unit.end; recv Unit as x; send x; return x;",
		"session ?Bool.?Bool.end; recv Bool as x; recv Bool as y; if x { if y { return x; } else { return y; } } else { return y; }",
		"session none; if true { return false; } else { return true; }",
	} {
		p, err := lang.Parse("nested.koto", strings.NewReader(source))
		if err == nil {
			_, err = lang.Check(p)
		}
		if err != nil {
			t.Fatal(err)
		}
	}
	var source strings.Builder
	source.WriteString("session " + strings.Repeat("?Bool.", 12) + strings.Repeat("!Bool.", 12) + "end;\n")
	for i := range 12 {
		fmt.Fprintf(&source, "recv Bool as x%d;\n", i)
	}
	for i := range 12 {
		fmt.Fprintf(&source, "send x%d;\n", i)
	}
	source.WriteString("return true;")
	p, err := lang.Parse("large.koto", strings.NewReader(source.String()))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := lang.Check(p); err == nil || !strings.Contains(err.Error(), "4096-node") {
		t.Fatalf("missing finite construction bound: %v", err)
	}
}

func unusedReceiveSource(n int) string {
	var src strings.Builder
	src.WriteString("session " + strings.Repeat("?Bool.", n) + "end;\n")
	for i := range n {
		fmt.Fprintf(&src, "recv Bool as x%d;\n", i)
	}
	src.WriteString("close; return ();")
	return src.String()
}

func TestUnusedReceiveContinuations(t *testing.T) {
	for _, n := range []int{3, 11, 40} {
		source := unusedReceiveSource(n)
		e, err := lang.ReadEndpoint("votes.koto", []byte(source))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := e.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		code := tree.Compact()
		if len(code) != n+2 || strings.Count(e.LeanResidual(tree), "(.shared ") != n {
			t.Fatalf("%d receives produced %d rows or an expanded proof", n, len(code))
		}
		for i := range n {
			if code[i].Kind != "receive" || code[i].Next != i+1 || code[i].No != i+1 {
				t.Fatalf("receive %d lost a reply or the shared successor", i)
			}
		}
		direct := e.Graph(tree)
		if n == 3 && len(direct) != 23 || n >= 11 && len(direct) != n+2 {
			t.Fatalf("%d receives have %d direct addresses", n, len(direct))
		}
		for _, g := range [][]lang.Instruction{code, direct} {
			if _, err := lang.ReadEndpoint("votes.kir", lang.EncodeImage(source, g)); err != nil {
				t.Fatal(err)
			}
		}
		// Only the false edge skips a required receive.
		code[0].No++
		if _, err := lang.ReadEndpoint("wrong.kir", lang.EncodeImage(source, code)); err == nil {
			t.Fatal("accepted a skipped receive")
		}
	}
}
