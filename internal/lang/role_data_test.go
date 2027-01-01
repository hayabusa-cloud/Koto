// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestRoleNestedComparisons(t *testing.T) {
	const source = `role Switches {
	  fn different(x: Bool, y: Bool): Bool = x != y;
	  session ?Bool.!Bool.repeat;
	  start Play();
	  state Play() { recv Bool as bit; send EXPR; become Play(); }
	}`
	read := func(expr string) *lang.Role {
		t.Helper()
		r, err := lang.ReadRole("switches.koto", []byte(strings.Replace(source, "EXPR", expr, 1)))
		if err != nil || r == nil {
			t.Fatalf("%s: %v", expr, err)
		}
		return r
	}
	for _, tc := range []struct{ prefix, want string }{
		{"true == (", "bit"},
		{"true != (", "!bit"},
		{"different(true, ", "!bit"},
	} {
		expr := strings.Repeat(tc.prefix, 11) + "bit" + strings.Repeat(")", 11)
		if !lang.SameGraph(read(expr).Code, read(tc.want).Code) {
			t.Errorf("different offers for %s and %s", expr, tc.want)
		}
	}
}

func TestRoleComparisonAfterSubstitution(t *testing.T) {
	// big expands to 3,070 nodes. Either argument can fit once, never twice.
	const source = `role Vote {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn big(x: Bool): Bool = four(four(twice(x)));
	  fn test(x: Bool, y: Bool): Bool = x == !y;
	  reduce test(big(true), false);
	  reduce test(false, big(true));
	  session !Bool.repeat;
	  start Play();
	  state Play() { send true; become Play(); }
	}`
	r, err := lang.ReadRole("vote.koto", []byte(source))
	if err != nil || r == nil {
		t.Fatal(err)
	}
	if got := strings.Join(r.Reductions(), ","); got != "true,true" {
		t.Errorf("unexpected votes: %s", got)
	}
	tooLarge := strings.Replace(source, "test(big(true), false)", "dup(big(true))", 1)
	if _, err := lang.ReadRole("vote.koto", []byte(tooLarge)); err == nil || !strings.Contains(err.Error(), "expanded expression exceeds") {
		t.Fatalf("expected the expression limit, got %v", err)
	}
	// Even the best orientation needs both operands.
	twoLarge := strings.NewReplacer("fn test", "reduce fn test", "test(big(true), false)", "test(big(true), big(false))").Replace(source)
	if _, err := lang.ReadRole("vote.koto", []byte(twoLarge)); err == nil || !strings.Contains(err.Error(), "expanded expression exceeds") {
		t.Fatalf("expected the expression limit after reduction, got %v", err)
	}
}

func TestRoleRepeatedComparisonOperand(t *testing.T) {
	const source = `role Election {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn big(x: Bool): Bool = four(four(twice(x)));
	  fn choose(c: Bool, x: Bool): Bool = select(c, x, !x);
	  session ?Bool.?Bool.!Bool.repeat;
	  start Play();
	  state Play() {
	    recv Bool as a;
	    recv Bool as b;
	    send EXPR;
	    become Play();
	  }
	}`
	read := func(expr string) (*lang.Role, error) {
		return lang.ReadRole("election.koto", []byte(strings.Replace(source, "EXPR", expr, 1)))
	}
	shared, err := read("choose(a, big(b))")
	if err != nil {
		t.Fatal(err)
	}
	repeated, err := read("select(a, big(b), !big(b))")
	if err != nil {
		t.Fatal(err)
	}
	if !lang.SameGraph(shared.Code, repeated.Code) {
		t.Fatal("writing the operand twice changed the reply")
	}
	// Equal sizes and matching operators alone do not establish a comparison.
	for _, expr := range []string{"select(a, big(b), !big(a))", "select(a, big(true), !big(false))"} {
		if _, err := read(expr); err == nil || !strings.Contains(err.Error(), "expanded expression exceeds") {
			t.Fatalf("%s: expected the expansion limit, got %v", expr, err)
		}
	}
}

func TestRoleComparisonAtExpansionLimit(t *testing.T) {
	// ready has exactly 4,096 nodes. Negating just the second occurrence
	// balances it before the enclosing comparison sees the first one.
	const source = `role Ballot {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn big(x: Bool): Bool = four(four(dup(x)));
	  fn quad(x: Bool): Bool = twice(x) && true;
	  fn flag(x: Bool): Bool = !quad(quad(quad(quad(x))));
	  fn ready(x: Bool): Bool = select(flag(false), big(x), !big(x));
	  session ?Bool.?Bool.!Bool.repeat;
	  start Vote();
	  state Vote() {
	    recv Bool as present;
	    recv Bool as bit;
	    send select(present, ready(bit), !ready(bit));
	    become Vote();
	  }
	}`
	direct := strings.Replace(source, "select(present, ready(bit), !ready(bit))", "present == bit", 1)
	want := readReductionRole(t, "direct.koto", []byte(direct))
	r := readReductionRole(t, "ballot.koto", []byte(source))
	saved := readReductionRole(t, "ballot.kir", lang.EncodeImage(source, r.Code))
	if !lang.SameGraph(r.Code, want.Code) || !lang.SameGraph(saved.Code, want.Code) {
		t.Fatal("balancing the repeated operand changed the ballot")
	}
	other := strings.Replace(source, "!ready(bit)", "!ready(present)", 1)
	if _, err := lang.ReadRole("different.koto", []byte(other)); err == nil || !strings.Contains(err.Error(), "expanded expression exceeds") {
		t.Fatalf("expected distinct slots to exceed the limit, got %v", err)
	}
}

func readReductionRole(t *testing.T, path string, data []byte) *lang.Role {
	t.Helper()
	r, err := lang.ReadRole(path, data)
	if err != nil || r == nil {
		t.Fatalf("%s: %v", path, err)
	}
	return r
}

func TestRoleReductionRestoresSource(t *testing.T) {
	// Reducing eligible to x erases the comparison in the caller.
	// The projection leaves no conditional for a local retry.
	const source = `role Election {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn big(x: Bool): Bool = four(four(twice(x)));
	  reduce fn eligible(x: Bool): Bool = x && true;
	  reduce eligible(false);
	  session ?Bool.?Bool.!Bool.repeat;
	  start Vote();
	  state Vote() {
	    recv Bool as ready;
	    recv Bool as bit;
	    send select(ready, eligible(big(bit)), !(big(bit) && true));
	    become Vote();
	  }
	}`
	direct := readReductionRole(t, "direct.koto", []byte(strings.Replace(source, "reduce fn", "fn", 1)))
	r := readReductionRole(t, "election.koto", []byte(source))
	saved := readReductionRole(t, "election.kir", lang.EncodeImage(source, r.Code))
	want := []string{"fn eligible(x: Bool): Bool = (x && true);", "false"}
	for _, role := range []*lang.Role{r, saved} {
		if !lang.SameGraph(direct.Code, role.Code) || !slices.Equal(role.Reductions(), want) {
			t.Fatalf("different offers or reductions: %v", role.Reductions())
		}
	}
	// With distinct operands, the original also exceeds the limit.
	large := strings.Replace(source, "!(big(bit)", "!(big(ready)", 1)
	if _, err := lang.ReadRole("large.koto", []byte(large)); err == nil || !strings.Contains(err.Error(), "expanded expression exceeds") {
		t.Fatalf("expected the expression limit, got %v", err)
	}
	// Once the original fits, a later error is the one to fix.
	typo := strings.Replace(source, "become Vote()", "become Next()", 1)
	if _, err := lang.ReadRole("typo.koto", []byte(typo)); err == nil || !strings.Contains(err.Error(), `unknown state "Next"`) {
		t.Fatalf("expected the unknown successor, got %v", err)
	}
}

func TestRoleReductionIndependentCalls(t *testing.T) {
	// The binding needs active reduced. The send needs eligible restored
	// through ready. Both use big, but live is just a slot in the send.
	const source = `role Ballot {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn big(x: Bool): Bool = four(four(twice(x)));
	  reduce fn eligible(x: Bool): Bool = x && true;
	  reduce eligible(false);
	  reduce fn active(x: Bool): Bool = x && x;
	  fn ready(x: Bool): Bool = eligible(x);
	  session ?Bool.?Bool.!Bool.repeat;
	  start Vote();
	  state Vote() {
	    recv Bool as present;
	    recv Bool as bit;
	    let live = active(big(bit));
	    send select(present, ready(big(live)), !(big(live) && true));
	    become Vote();
	  }
	}`
	direct := readReductionRole(t, "direct.koto", []byte(strings.Replace(source, "reduce fn eligible", "fn eligible", 1)))
	r := readReductionRole(t, "ballot.koto", []byte(source))
	saved := readReductionRole(t, "ballot.kir", lang.EncodeImage(source, r.Code))
	want := []string{"fn eligible(x: Bool): Bool = (x && true);", "false", "fn active(x: Bool): Bool = x;"}
	for _, role := range []*lang.Role{r, saved} {
		if !lang.SameGraph(direct.Code, role.Code) || !slices.Equal(role.Reductions(), want) {
			t.Fatalf("different offers or reductions: %v", role.Reductions())
		}
	}
}

func TestRoleReductionKeepsEnclosingComparison(t *testing.T) {
	// keep must match the other operand of the first comparison. In
	// the send, veto must use c only once. Both simplify the same test.
	const source = `role Election {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn small(x: Bool): Bool = four(four(x));
	  fn big(x: Bool): Bool = small(twice(x));
	  reduce fn keep(a: Bool, b: Bool, c: Bool): Bool = select(dup(c), !a, b);
	  reduce fn veto(a: Bool, b: Bool, c: Bool): Bool = select(dup(c), !a, !b);
	  reduce fn vote(a: Bool, b: Bool, c: Bool): Bool = (b && b && c && c && b) == a;
	  session ?Bool.!Bool.repeat;
	  start Play();
	  state Play() {
	    recv Bool as bit;
	    let agreed = select(true, keep(big(bit), false, true), !select(dup(true), !big(bit), false));
	    send agreed || (vote(small(true), true, true) && veto(big(bit), false, four(twice(true))));
	    become Play();
	  }
	}`
	r := readReductionRole(t, "election.koto", []byte(source))
	want := []string{
		"fn keep(a: Bool, b: Bool, c: Bool): Bool = select(dup(c), !a, b);",
		"fn veto(a: Bool, b: Bool, c: Bool): Bool = select(c, !a, !b);",
	}
	if got := r.Reductions(); len(got) != 3 || !slices.Equal(got[:2], want) {
		t.Fatalf("unexpected reductions: %v", got)
	}
}

func TestRoleReductionPreservesComparisonBudget(t *testing.T) {
	// The caller can afford one copy of big. The comparison may appear
	// only after substitution. Independently, cancel must eliminate c
	// or its two comparisons will each need a copy of big.
	const source = `role Election {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn big(x: Bool): Bool = four(four(twice(x)));
	  fn small(x: Bool): Bool = four(four(x));
	  VOTE
	  reduce fn first(x: Bool, y: Bool): Bool = select(true, x, y);
	  reduce fn invert(x: Bool, y: Bool): Bool = select(true, !x, y);
	  reduce fn pick(x: Bool, y: Bool, c: Bool): Bool = select(c && true, x, y);
	  reduce fn veto(a: Bool, b: Bool, c: Bool): Bool = select(dup(c), !a, !b);
	  reduce fn cancel(a: Bool, b: Bool, c: Bool): Bool = (a == c) == (c != b);
	  fn decide(x: Bool): Bool = CALL;
	  session ?Bool.!Bool.repeat;
	  start Play();
	  state Play() {
	    recv Bool as bit;
	    let extra = cancel(true, true, big(bit));
	    send decide(big(bit)) || extra;
	    become Play();
	  }
	}`
	const comparison = "(b && b && c && c && b) == a"
	for _, tc := range []struct{ name, body, call string }{
		{"comparison", comparison, "vote(x, true, true)"},
		{"nested argument", comparison, "vote(x, cancel(true, false, x), true)"},
		{"left sibling", comparison, "cancel(true, false, x) && vote(x, true, true)"},
		{"right sibling", comparison, "vote(x, true, true) && cancel(true, false, x)"},
		// Neither call overflows on its own. Only the final conjunction
		// with x needs to recover a copy of small (766 nodes).
		{"combined", comparison, "cancel(true, false, x) && vote(small(true), true, true) && x"},
		// cancel eliminates x before decide receives big(bit). Restoring
		// cancel here would bring back two copies of that argument.
		{"forwarded argument", comparison, "cancel(true, four(true), x) && vote(small(true), true, true) && x"},
		// Reducing veto rebuilds both negations. Retrying vote must
		// keep veto's single use of c or the conjunction exceeds the limit.
		{"unchanged arms", comparison, "vote(small(true), true, true) && veto(x, false, four(twice(true)))"},
		{"shared argument", "select(!c, a, !b)", "vote(x, x, pick(true, false, true))"},
		{"supplied negation", "select(!c, a, b)", "vote(first(x, false), invert(x, true), true)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			program := func(decl string) *lang.Role {
				t.Helper()
				return readReductionRole(t, "election.koto", []byte(strings.NewReplacer("VOTE", decl, "CALL", tc.call).Replace(source)))
			}
			vote := "fn vote(a: Bool, b: Bool, c: Bool): Bool = " + tc.body + ";"
			direct := program(vote)
			reduced := program("reduce " + vote)
			if got, want := reduced.Reductions()[1:], direct.Reductions(); !slices.Equal(got, want) {
				t.Fatalf("changed other reductions: %v, want %v", got, want)
			}
			printed := program(reduced.Reductions()[0])
			saved := readReductionRole(t, "election.kir", lang.EncodeImage(reduced.Source, reduced.Code))
			if !slices.Equal(saved.Reductions(), reduced.Reductions()) {
				t.Fatal("image changed the chosen reductions")
			}
			for _, r := range []*lang.Role{reduced, printed, saved} {
				if !lang.SameGraph(direct.Code, r.Code) {
					t.Fatal("reduction changed the decision")
				}
			}
		})
	}
}
