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
	p, err := lang.ReadEndpoint("branch.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := p.Elaborate()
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
		{"session none; return () != false;", "requires Bool"},
		{"session none; return true != ();", "requires Bool"},
		{"session none; return () == false;", "requires Bool"},
		{"session none; return true || false == ();", "requires Bool"},
		{"resource fd f; session none; let held = f; let b = held == true; release held; return b;", "requires a move or release"},
		{"resource fd f; session none; let held = f; let b = false && true == held; release held; return b;", "requires a move or release"},
		{"resource fd f; session none; let held = f; let b = false != held; release held; return b;", "requires a move or release"},
		{"session none; return false && (true != missing);", "unbound value"},
		{"session none; return true ! = false;", "expected"},
		{"session none; let x = x; return x;", "unbound value"},
		{"session none; let x = true; let x = false; return x;", "already bound"},
		{"session ?Unit.end; let x = (); recv Unit as x; return x;", "already bound"},
		{"resource buffer x; session none; let x = true; return ();", "shadows a resource"},
		{"session none; if true { let x = true; return x; } else { return x; }", "unbound value"},
		{"session none; return true & & false;", "expected"},
		{"session none; return true |/* gap */| false;", "expected"},
	} {
		p, err := lang.ReadEndpoint("bad.koto", []byte(tc.source))
		if err == nil {
			_, _, err = p.Check()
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
	p, err := lang.ReadEndpoint("policy.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := p.Elaborate()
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

func TestBooleanComparisons(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"false && false != true", false},
		{"true || true != true", true},
		{"(false && false) != true", true},
		{"!false != true", false},
		{"true != false != true", false},
		{"true == true", true},
		{"true == false", false},
		{"false == true", false},
		{"false == false", true},
		{"false && true == false", false},
		{"true || false == false && false", true},
		{"!true == false != true", false},
		{"false == (true && !true)", true},
	} {
		p, err := lang.ReadEndpoint("policy.koto", []byte("session none; return "+tc.expr+";"))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := p.Elaborate()
		if err != nil || tree.Value != (lang.Value{Type: lang.Bool, Bool: tc.want}) {
			t.Fatalf("%s: got %+v, %v", tc.expr, tree, err)
		}
	}

	// Each comparison adds two choices even when nested on the right.
	const depth = 10
	for _, op := range []string{"!=", "=="} {
		expr := strings.Repeat("true "+op+" (", depth) + "false" + strings.Repeat(")", depth)
		p, err := lang.ReadEndpoint("nested.koto", []byte("session none; return "+expr+";"))
		if err != nil {
			t.Fatal(err)
		}
		if n := strings.Count(p.LeanSurface(), "(.choose "); n != 2*depth {
			t.Fatalf("encoded %d choices for %d nested %s comparisons", n, depth, op)
		}
	}
}

func TestReturnDiagnostics(t *testing.T) {
	for _, tc := range []struct{ source, position string }{
		{"session none;\nreturn missing;", "2:8"},
		{"session none;\nif false {\n  return missing;\n} else { return (); }", "3:10"},
		{"session none;\nif true { return (); } else {\n  if false { return (); } else {\n    return missing;\n  }\n}", "4:12"},
		{"session none;\nreturn /* comment */\n  missing;", "3:3"},
		{"session none;\nreturn ( /* π */ missing );", "2:18"},
		{"session none;\nreturn true &&\n\tmissing;", "3:2"},
		{"session none;\nif false {\n\treturn true != (!missing);\n} else { return false; }", "3:19"},
	} {
		p, err := lang.ReadEndpoint("result.koto", []byte(tc.source))
		if err != nil {
			t.Fatal(err)
		}
		_, _, err = p.Check()
		want := "result.koto:" + tc.position + `: unbound value "missing"`
		if err == nil || err.Error() != want {
			t.Errorf("want %q; got %v", want, err)
		}
	}
}

func TestOperandDiagnostics(t *testing.T) {
	for _, tc := range []struct{ body, location string }{
		{"let x = true ||\n  missing; return ();", "3:3"},
		{"if !missing { return (); } else { return (); }", "2:5"},
		{"let (x: Bool) = if true { (true) } else {\n  (false || missing)\n}; return x;", `3:13: argument for "x"`},
		{"return reset {\n  return true == (!missing);\n};", "3:20"},
		{"return reset { let x = shift k {\n return resume k(true && missing); }; return x; };", "3:26"},
	} {
		p, err := lang.ReadEndpoint("operand.koto", []byte("session none;\n"+tc.body))
		if err == nil {
			_, _, err = p.Check()
		}
		want := "operand.koto:" + tc.location + `: unbound value "missing"`
		if err == nil || err.Error() != want {
			t.Errorf("%s: want %q; got %v", tc.body, want, err)
		}
	}
}

func TestResourceOperandDiagnostics(t *testing.T) {
	const start = "resource buffer payload; session none; "
	const join = "let (x: Bool) = if true { (bit) } else { (false) }; "
	for _, tc := range []struct{ prefix, name string }{
		{"", "payload"},
		{"let held = payload;", "held"},
		{"let (held: buffer) = if true { (payload) } else { (payload) };", "held"},
	} {
		for _, suffix := range []string{"", join} {
			source := start + tc.prefix + "\nlet bit = !" + tc.name + "; " + suffix + "release " + tc.name + "; return bit;"
			p, err := lang.ReadEndpoint("resource.koto", []byte(source))
			if err == nil {
				_, _, err = p.Check()
			}
			want := fmt.Sprintf("resource.koto:2:12: owned resource %q requires a move or release", tc.name)
			if err == nil || err.Error() != want {
				t.Errorf("%s: want %q; got %v", source, want, err)
			}
		}
	}
}

func TestNestedBindingsAndBudget(t *testing.T) {
	for _, source := range []string{
		"session ?Unit.!Unit.end; recv Unit as x; send x; return x;",
		"session ?Bool.?Bool.end; recv Bool as x; recv Bool as y; if x { if y { return x; } else { return y; } } else { return y; }",
		"session none; if true { return false; } else { return true; }",
	} {
		p, err := lang.ReadEndpoint("nested.koto", []byte(source))
		if err == nil {
			_, _, err = p.Check()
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
	p, err := lang.ReadEndpoint("large.koto", []byte(source.String()))
	if err != nil {
		t.Fatal(err)
	}
	if _, _, err := p.Check(); err == nil || !strings.Contains(err.Error(), "4096-node") {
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

func forwardingRounds(n int) (session, actions string) {
	var body strings.Builder
	for i := range n {
		fmt.Fprintf(&body, "recv Bool as vote%[1]d; send vote%[1]d;\n", i)
	}
	return strings.Repeat("?Bool.!Bool.", n), body.String()
}

func TestForwardingRounds(t *testing.T) {
	// Even twelve rounds would repeat the same sends thousands of times
	// if the proof unfolded every path.
	for _, rounds := range []int{12, 16, 40} {
		session, actions := forwardingRounds(rounds)
		source := "session " + session + "end;\n" + actions + "close; return ();"
		ep, err := lang.ReadEndpoint("referee.koto", []byte(source))
		if err != nil {
			t.Fatal(err)
		}
		tree, out, err := ep.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		code := ep.Graph(tree)
		if len(code) != 3*rounds+2 || tree.Depth() != 2*rounds+1 {
			t.Fatalf("%d rounds: %d instructions, depth %d", rounds, len(code), tree.Depth())
		}
		checkRelay(t, code, 0, rounds, lang.Value{Type: lang.Unit})
		if sends := strings.Count(ep.LeanTree(tree), "(.send "); sends != 2*rounds {
			t.Fatalf("%d rounds: continuation contains %d sends, want %d", rounds, sends, 2*rounds)
		}
		if cert := lang.BranchCertificate(ep.Program, tree, out, code); !strings.Contains(cert, "ClosedContinuation.closed source") {
			t.Fatalf("%d rounds: source proof rebuilds the suffix for each reply", rounds)
		}
	}
}

func checkRelay(t *testing.T, code []lang.Instruction, pc, rounds int, want lang.Value) {
	t.Helper()
	for i := range rounds {
		recv := code[pc]
		yes, no := code[recv.Next], code[recv.No]
		if recv.Kind != "receive" || yes.Action.Kind != "send" || no.Action.Kind != "send" ||
			yes.Action.Value != (lang.Value{Type: lang.Bool, Bool: true}) || no.Action.Value != (lang.Value{Type: lang.Bool}) || yes.Next != no.Next {
			t.Fatalf("round %d: receive %+v, true %+v, false %+v", i, recv, yes, no)
		}
		pc = yes.Next
	}
	if end := code[code[pc].Next]; code[pc].Action.Kind != "close" || end.Kind != "return" || end.Value != want {
		t.Fatalf("expected a close and return of %+v, got %+v and %+v", want, code[pc], end)
	}
}

func TestForwardingKeepsEarlierVotesAndPhysicalOwners(t *testing.T) {
	const rounds = 16
	session, actions := forwardingRounds(rounds)
	source := "resource buffer a; resource buffer b; session ?Bool.?Bool.!Bool.!Bool." + session + `end;
recv Bool as first;
let (left: buffer, right: buffer) = if first { (a, b) } else { (b, a) };
recv Bool as second; send second; send first;` + actions + "close; release left; release right; return second;"
	ep, err := lang.ReadEndpoint("handoff.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := ep.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	for bits := range 4 {
		p := tree
		first, second := bits&2 != 0, bits&1 != 0
		receive := func(value bool) {
			t.Helper()
			if p.Kind != "receive" {
				t.Fatalf("votes %02b: expected receive, got %s", bits, p.Kind)
			}
			if value {
				p = p.Next
			} else {
				p = p.No
			}
		}
		send := func(value bool) {
			t.Helper()
			if p.Action.Kind != "send" || p.Action.Value != (lang.Value{Type: lang.Bool, Bool: value}) {
				t.Fatalf("votes %02b: expected send %t, got %+v", bits, value, p.Action)
			}
			p = p.Next
		}
		receive(first)
		receive(second)
		send(second)
		send(first)
		for i := range rounds {
			bit := i%2 == 0
			receive(bit)
			send(bit)
		}
		left := 1
		if first {
			left = 0
		}
		if p.Action.Kind != "close" || p.Next.Action.Kind != "release" || p.Next.Action.Resource != left ||
			p.Next.Next.Action.Kind != "release" || p.Next.Next.Action.Resource != 1-left ||
			p.Next.Next.Next.Kind != "return" || p.Next.Next.Next.Value != (lang.Value{Type: lang.Bool, Bool: second}) {
			t.Fatalf("votes %02b: wrong close, release order or return", bits)
		}
	}
}

func previewSource(n int, result string) string {
	var src strings.Builder
	src.WriteString("session " + strings.Repeat("?Bool.", n) + "end;\n")
	for i := range n {
		fmt.Fprintf(&src, "recv Bool as x%[1]d; let preview%[1]d = !x%[1]d; let vote%[1]d = preview%[1]d;\n", i)
	}
	fmt.Fprintf(&src, "close; return %s;", result)
	return src.String()
}

func TestUnusedDefinitions(t *testing.T) {
	// Eleven votes can be expanded within the fork budget. Sixteen cannot.
	// Both should need only one copy of each unused vote's continuation.
	for _, tc := range []struct {
		inputs int
		result string
		shared int
	}{
		{11, "()", 11}, {11, "vote10", 10},
		{16, "()", 16}, {16, "vote15", 15},
	} {
		inputs, result := tc.inputs, tc.result
		ep, err := lang.ReadEndpoint("votes.koto", []byte(previewSource(inputs, result)))
		if err != nil {
			t.Fatal(err)
		}
		tree, _, err := ep.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		if tree.NeedsIndexedProof() || strings.Count(ep.LeanResidual(tree), "(.shared ") != tc.shared {
			t.Fatalf("%d votes returning %s: expected %d shared receives in the proof", inputs, result, tc.shared)
		}
		graph := tree.Compact()
		for _, lastBit := range []bool{false, true} {
			pc := 0
			for i := range inputs {
				row := graph[pc]
				live := result != "()" && i == inputs-1
				if row.Kind != "receive" || (row.Next != row.No) != live {
					t.Fatalf("return %s, receive %d: %+v", result, i, row)
				}
				pc = row.Next
				if !lastBit {
					pc = row.No
				}
			}
			close := graph[pc]
			want := lang.Value{Type: lang.Unit}
			if result != "()" {
				want = lang.Value{Type: lang.Bool, Bool: !lastBit}
			}
			if close.Action.Kind != "close" || graph[close.Next].Kind != "return" || graph[close.Next].Value != want {
				t.Fatalf("return %s, last bit %t: wrong close or result", result, lastBit)
			}
		}
	}
	source := strings.Replace(previewSource(16, "()"), "!x0", "!()", 1)
	p, err := lang.ReadEndpoint("bad.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	if _, _, err := p.Check(); err == nil || !strings.Contains(err.Error(), "requires Bool") {
		t.Fatalf("ill-typed unused preview: %v", err)
	}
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
		code := e.Graph(tree)
		if len(code) != n+2 || strings.Count(e.LeanResidual(tree), "(.shared ") != n {
			t.Fatalf("%d receives produced %d rows or an expanded proof", n, len(code))
		}
		for i := range n {
			if code[i].Kind != "receive" || code[i].Next != i+1 || code[i].No != i+1 {
				t.Fatalf("receive %d lost a reply or the shared successor", i)
			}
		}
		if _, err := lang.ReadEndpoint("votes.kir", lang.EncodeImage(source, code)); err != nil {
			t.Fatal(err)
		}
		// Only the false edge skips a required receive.
		code[0].No++
		if _, err := lang.ReadEndpoint("wrong.kir", lang.EncodeImage(source, code)); err == nil {
			t.Fatal("accepted a skipped receive")
		}
	}
}
