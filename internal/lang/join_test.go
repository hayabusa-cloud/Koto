// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"bytes"
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestJoinOwnerPermutation(t *testing.T) {
	const source = `resource fd outer; resource buffer a; resource fd spare; resource buffer b; resource buffer c;
		session ?Bool.?Bool.!Bool.end; recv Bool as first; recv Bool as second;
		let (bit: Bool,x: buffer,y: buffer,z: buffer) = if first { (true,a,b,c) } else { (false,b,c,a) };
		let (u: buffer,v: buffer,w: buffer) = if second { (x,y,z) } else { (z,x,y) };
		send bit; release u; release v; release w; close; return bit;`
	p, err := lang.Parse("cycle.koto", strings.NewReader(source))
	if err != nil {
		t.Fatal(err)
	}
	root, out, err := lang.Elaborate(p)
	if err != nil || !slices.Equal(out.Resources, []lang.Resource{p.Resources[0], p.Resources[2]}) || out.HasSession {
		t.Fatalf("caller ledger %+v, error %v", out, err)
	}
	for _, tc := range []struct {
		first, second bool
		order         []int
	}{
		{true, true, []int{1, 3, 4}}, {true, false, []int{4, 1, 3}},
		{false, true, []int{3, 4, 1}}, {false, false, []int{1, 3, 4}},
	} {
		node := root
		for _, reply := range []bool{tc.first, tc.second} {
			if node.Kind != "receive" {
				t.Fatalf("missing vote before %+v", tc)
			}
			if reply {
				node = node.Next
			} else {
				node = node.No
			}
		}
		if node.Action.Kind != "send" || node.Action.Value.Bool != tc.first {
			t.Fatalf("wrong outgoing value for %+v", tc)
		}
		node = node.Next
		for _, id := range tc.order {
			if node.Action.Kind != "release" || node.Action.Resource != id {
				t.Fatalf("wanted physical buffer %d for %+v, got %+v", id, tc, node.Action)
			}
			node = node.Next
		}
		if node.Action.Kind != "close" || node.Next.Kind != "return" || node.Next.Value.Bool != tc.first {
			t.Fatalf("wrong return for %+v", tc)
		}
	}
	code := root.Compact()
	for i := range code {
		if code[i].Action.Kind == "release" {
			code[i].Action.Resource = 0
			break
		}
	}
	if _, err := lang.ReadEndpoint("wrong.kir", lang.EncodeImage(source, code)); err == nil {
		t.Fatal("admitted a layout that released the caller's outer fd")
	}
	bad := strings.Replace(source, "let (bit:", "let moved = a; let (bit:", 1)
	bad = strings.Replace(bad, "if first { (true,a,b,c) }", "if true { (true,moved,b,c) }", 1)
	q, err := lang.Parse("stale.koto", strings.NewReader(bad))
	if err == nil {
		_, err = lang.Check(q)
	}
	if err == nil || !strings.Contains(err.Error(), "moved") {
		t.Fatalf("stale owner on untaken edge: %v", err)
	}
}

func TestJoinArguments(t *testing.T) {
	doc, err := os.ReadFile("../../examples/joins/vote.koto")
	if err != nil {
		t.Fatal(err)
	}
	explicit := `resource buffer left; resource buffer right; session ?Bool.!Bool.end;
		recv Bool as vote;
		if vote { send true; release left; release right; close; return true; }
		else { send false; release right; release left; close; return false; }`
	graph := func(source string) ([]lang.Instruction, lang.Program) {
		t.Helper()
		p, err := lang.Parse("vote.koto", strings.NewReader(source))
		if err != nil {
			t.Fatal(err)
		}
		root, out, err := lang.Elaborate(p)
		if err != nil || out.Type != lang.Bool || len(out.Resources) != 0 || out.HasSession {
			t.Fatalf("result %+v, %v", out, err)
		}
		return root.Compact(), p
	}
	code, p := graph(string(doc))
	comparison, _ := graph(explicit)
	if !lang.SameGraph(code, comparison) {
		t.Fatalf("structured and explicit endpoints differ: %v and %v", code, comparison)
	}
	if !strings.Contains(p.LeanSurface(), "Koto.JoinSelection.elaborate") || strings.Count(p.LeanSurface(), "(.release "+lang.LeanName("first")+")") != 1 {
		t.Fatalf("expected one independently checked authored body: %s", p.LeanSurface())
	}
	if _, err := lang.ReadEndpoint("vote.kir", lang.EncodeImage(string(doc), code)); err != nil {
		t.Fatal(err)
	}
	formatted, err := lang.Format("vote.koto", doc)
	if err != nil || !bytes.Equal(formatted, doc) {
		t.Fatalf("format: %v\n%s", err, formatted)
	}
	for _, tc := range []struct{ before, after, contains string }{
		{"(false, right, left)", "(false, right, right)", "moved"},
		{"resource buffer right", "resource fd right", "requires an owned buffer"},
		{"if vote", "if ()", "if requires Bool"},
		{"(false, right, left)", "(( ), right, left)", "expected Bool"},
		{"(true, left, right)", "(bit, left, right)", "unbound value"},
		{"recv Bool as vote;", "recv Bool as vote; let moved = left;", "moved"},
		{"recv Bool as vote;", "recv Bool as vote; release left;", "already released"},
		{"release second;", "", "still owns"},
		{"(false, right, left)", "(false, right)", "expected"},
		{"second: buffer", "first: buffer", "already bound"},
	} {
		changed := strings.Replace(string(doc), tc.before, tc.after, 1)
		// Admission must inspect the false edge even with a statically true guard.
		if tc.contains == "expected Bool" {
			changed = strings.Replace(changed, "if vote", "if true", 1)
		}
		p, err := lang.Parse("bad.koto", strings.NewReader(changed))
		if err == nil {
			_, err = lang.Check(p)
		}
		if err == nil || !strings.Contains(err.Error(), tc.contains) {
			t.Errorf("change %q to %q: %v", tc.before, tc.after, err)
		}
	}
}

func TestJoinSimultaneousScope(t *testing.T) {
	const input = `resource buffer initial; session ?Bool.end; recv Bool as b;
	  let moved = initial;
	  let (x: Bool, a: buffer) = if b { (!b, moved) } else { (b, moved) };
	  let (y: Bool, h: buffer) = if x { (!x, a) } else { (x, a) };
	  release h; close; return y;`
	p, err := lang.Parse("nested.koto", strings.NewReader(input))
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := lang.Elaborate(p)
	if err != nil || len(out.Resources) != 0 || out.HasSession || out.Type != lang.Bool {
		t.Fatalf("nested binding: %+v, %v", out, err)
	}
	if _, err := lang.ReadEndpoint("nested.kir", lang.EncodeImage(input, tree.Compact())); err != nil {
		t.Fatal(err)
	}
	// A later position on the same edge cannot use an earlier new scalar.
	bad := "session none; let (x: Bool, y: Bool) = if true { (true, true) } else { (false, x) }; return y;"
	if _, err := lang.Parse("forward.koto", strings.NewReader(bad)); err == nil || !strings.Contains(err.Error(), "unbound value") {
		t.Fatal(err)
	}
}

func TestJoinCommonOwners(t *testing.T) {
	const start = "resource buffer payload; session ?Bool.!Bool.end; recv Bool as vote;"
	graph := func(input string) []lang.Instruction {
		t.Helper()
		p, err := lang.Parse("common.koto", strings.NewReader(input))
		if err != nil {
			t.Fatal(err)
		}
		tree, out, err := lang.Elaborate(p)
		if err != nil || out.HasSession || len(out.Resources) != 0 || out.Type != lang.Bool {
			t.Fatalf("elaborating shared join: %+v, %v", out, err)
		}
		code := tree.Compact()
		if _, err := lang.ReadEndpoint("common.kir", lang.EncodeImage(input, code)); err != nil {
			t.Fatal(err)
		}
		return code
	}
	for _, count := range []int{21, 40} {
		var source strings.Builder
		source.WriteString(start + " let bit0 = false;")
		owner := "payload"
		for i := 1; i <= count; i++ {
			fmt.Fprintf(&source, " let (bit%d: Bool, held%d: buffer, u%d: Unit) = if vote { (!bit%d, %s, ()) } else { (bit%d, %s, ()) };", i, i, i, i-1, owner, i-1, owner)
			owner = fmt.Sprintf("held%d", i)
		}
		fmt.Fprintf(&source, " send bit%d; release %s; close; return bit%d;", count, owner, count)
		result := "vote"
		if count%2 == 0 {
			result = "false"
		}
		want := graph(start + " send " + result + "; release payload; close; return " + result + ";")
		if got := graph(source.String()); !lang.SameGraph(got, want) {
			t.Errorf("%d joins yielded %v, want %v", count, got, want)
		}
	}
	for _, tc := range []struct{ body, message string }{
		{"let (u: Unit) = if () { (()) } else { (()) }; release payload;", "if requires Bool"},
		{"let (u: Unit) = if true { (()) } else { (false) }; release payload;", "expected Unit"},
		{"let moved = payload; let (h: buffer) = if true { (payload) } else { (payload) }; release h;", "moved"},
		{"let (h: buffer, k: buffer) = if true { (payload, payload) } else { (payload, payload) }; release h; release k;", "moved"},
	} {
		p, err := lang.Parse("invalid.koto", strings.NewReader("resource buffer payload; session none; "+tc.body+" return ();"))
		if err == nil {
			_, err = lang.Check(p)
		}
		if err == nil || !strings.Contains(err.Error(), tc.message) {
			t.Errorf("%s: got %v, want %q", tc.body, err, tc.message)
		}
	}
}
