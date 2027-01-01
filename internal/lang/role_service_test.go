// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package lang

import (
	"reflect"
	"slices"
	"strings"
	"testing"
)

const gateService = `role Gate {
  type Visit = (foundKey: Bool, mayEnter: Bool);
  type Turn = (open: Bool, keep: Bool);
  fn enter(held: Bool, v: Visit): Turn = Turn((held || v.foundKey) && v.mayEnter, (held || v.foundKey) && !v.mayEnter);
  reduce enter(false, Visit(true, false));
  reduce fn holding(v: Visit): Turn = enter(true, v);
  serve(false, enter) {
    law access(key, v, t) = t.open == ((key || v.foundKey) && v.mayEnter);
    law inventory(key, v, t) = t.keep == ((key || v.foundKey) && !t.open);
  }
}`

func TestServiceErasure(t *testing.T) {
	s := mustRole(t, gateService)
	explicit := mustRole(t, `role Gate {
	  type Visit = (foundKey: Bool, mayEnter: Bool);
	  session ?Visit.!Bool.repeat;
	  start Wait(false);
	  state Wait(key: Bool) {
	    recv Visit as v;
	    let ready = key || v.foundKey;
	    let open = ready && v.mayEnter;
	    send open;
	    become Wait(ready && !open);
	  }
	}`)
	if !SameGraph(s.Code, explicit.Code) || !reflect.DeepEqual(s.WireFields(), explicit.WireFields()) {
		t.Fatal("service changed the graph or dropped a field when the key was held")
	}
	if s.Contract.Cases != 8 || !slices.Equal(s.Contract.Laws, []string{"access", "inventory"}) ||
		!slices.Equal(s.Reductions(), []string{"Turn(false, true)", "fn holding(v: Visit): Turn = Turn(v.mayEnter, !v.mayEnter);"}) {
		t.Fatalf("contract %+v, reductions %q", s.Contract, s.Reductions())
	}
	fmt, err := Format("gate.koto", []byte(gateService))
	if err != nil || string(fmt) != gateService+"\n" {
		t.Fatalf("format: %v\n%s", err, fmt)
	}
	image, err := ReadRole("gate.kir", EncodeImage(s.Source, s.Code))
	if err != nil || !reflect.DeepEqual(image.Contract, s.Contract) || !slices.Equal(image.Reductions(), s.Reductions()) {
		t.Fatalf("image lost service evidence: %v", err)
	}
	peer := mustRole(t, `role Room {
	  type Visit = (foundKey: Bool, mayEnter: Bool);
	  session !Visit.?Bool.repeat;
	  start Play();
	  state Play() {send Visit(true, false);recv Bool as ok;become Play();}
	}`)
	if !s.MatchesMessage(0, peer, 0) || !s.MatchesMessage(1, peer, 1) {
		t.Fatal("inferred service session does not match the explicit peer")
	}
}

func TestServiceEnumReduction(t *testing.T) {
	role := mustRole(t, `role Signal {
	  type Light = Dark | Green | Yellow | Red;
	  type Switch = (which: Light, active: Bool);
	  type Turn = (reply: Switch, next: Light);
	  fn next(s: Light, on: Bool): Turn = Turn(Switch(s, on), select(on, Green, Dark));
	  reduce next(Red, false);
	  reduce fn show(s: Light): Switch = next(s, true).reply;
	  serve(Dark, next) {
	    law status(s, on, t) = t.reply == Switch(s, on);
	    law power(s, on, t) = t.next == select(on, Green, Dark);
	  }
	}`)
	want := []string{"Turn(Switch(Red, false), Dark)", "fn show(s: Light): Switch = Switch(s, true);"}
	if got := role.Reductions(); !slices.Equal(got, want) {
		t.Fatalf("got %v, want %v", got, want)
	}
}

func TestReduceSeatSelection(t *testing.T) {
	const source = `role Match {
	  type Seat = A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P;
	  type Pair = (first: Seat, second: Seat);
	  fn pick(a: Seat, b: Seat, left: Bool, active: Bool): Seat = select(active && left, a, b);
	  reduce fn winner(a: Seat, b: Seat, left: Bool): Seat = pick(a, b, left, true);
	  reduce fn choose(pair: Pair, left: Bool): Seat = winner(pair.first, pair.second, left);
	  reduce choose(Pair(A, P), false);
	  session ?Bool.!Seat.repeat;
	  start Play();
	  state Play() {
	    recv Bool as left;
	    send choose(Pair(A, P), left);
	    become Play();
	  }
	}`
	r := mustRole(t, source)
	want := []string{
		"fn winner(a: Seat, b: Seat, left: Bool): Seat = select(left, a, b);",
		"fn choose(pair: Pair, left: Bool): Seat = select(left, pair.first, pair.second);",
		"P",
	}
	if got := r.Reductions(); !slices.Equal(got, want) {
		t.Fatalf("got %v, want %v", got, want)
	}
	direct := mustRole(t, strings.ReplaceAll(source, "reduce fn", "fn"))
	if !SameGraph(r.Code, direct.Code) {
		t.Fatal("specialization changed the emitted offers")
	}
}

func TestReduceKeepsCompactEquality(t *testing.T) {
	const source = `role Match {
	  type Seat = A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P;
	  type Pair = (first: Seat, second: Seat);
	  reduce fn same(pair: Pair): Bool = pair.first == pair.second;
	  reduce same(Pair(D, E));
	  reduce same(Pair(P, P));
	  session !Bool.repeat;
	  start Play();
	  state Play() {send same(Pair(D, E)); become Play();}
	}`
	r := mustRole(t, source)
	want := []string{"fn same(pair: Pair): Bool = (pair.first == pair.second);", "false", "true"}
	if got := r.Reductions(); !slices.Equal(got, want) {
		t.Fatalf("got %v, want %v", got, want)
	}
}

func TestReduceSeparateFields(t *testing.T) {
	const source = `role Match {
	  type Seat = A | B | C | D;
	  type Player = (seat: Seat, ready: Bool);
	  type Pair = (left: Player, right: Player);
	  reduce fn report(p: Pair): Player = Player(p.right.seat, p.left.ready && p.right.ready);
	  reduce report(Pair(Player(A, true), Player(D, true)));
	  reduce report(Pair(Player(B, false), Player(C, true)));
	  reduce report(Pair(Player(D, true), Player(A, false)));
	  session !Bool.repeat;
	  start Play();
	  state Play() {send true; become Play();}
	}`
	r := mustRole(t, source)
	want := []string{"Player(D, true)", "Player(C, false)", "Player(A, false)"}
	if got := r.Reductions()[1:]; !slices.Equal(got, want) {
		t.Fatalf("separate field reductions: %v, want %v", got, want)
	}
}

func TestReduceTwelveSwitches(t *testing.T) {
	const switches = `reduce fn toggled(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool,
	    g: Bool, h: Bool, i: Bool, j: Bool, k: Bool, l: Bool): Bool =
	    a != b != c != d != e != f != g != h != i != j != k != l;`
	r := mustRole(t, strings.Replace(gateService, "reduce enter(false, Visit(true, false));", switches, 1))
	got := r.Reductions()[0]
	if strings.Count(got, "!=") != 11 || strings.Contains(got, "select") {
		t.Fatalf("expanded switches into a decision tree: %s", got)
	}
}

func TestReducePreservesCallerBudget(t *testing.T) {
	// Testing c first has the same size here, but duplicates a. In the
	// call below, each copy of a expands to 3070 nodes.
	const source = `role Election {
	  fn dup(x: Bool): Bool = x && x;
	  fn twice(x: Bool): Bool = dup(dup(x));
	  fn four(x: Bool): Bool = twice(twice(x));
	  fn eight(x: Bool): Bool = four(four(x));
	  reduce fn vote(a: Bool, b: Bool, c: Bool): Bool = select(a, b || c, b && c);
	  fn eligible(x: Bool, b: Bool, c: Bool): Bool = vote(eight(twice(x)), b, c);
	  reduce eligible(true, false, true);
	  session !Bool.repeat;
	  start Play();
	  state Play() {send eligible(false, true, true); become Play();}
	}`
	r := mustRole(t, source)
	if got := r.Reductions()[1]; got != "true" {
		t.Fatal(got)
	}
}

func TestServiceAdmission(t *testing.T) {
	for _, tc := range []struct{ from, to, want string }{
		{"serve(false, enter)", "serve(false, other)", "function of state and input"},
		{"serve(false, enter)", "serve(Visit(true,true), enter)", "initial state Bool"},
		{"serve(false, enter)", "resource fd x; serve(false, enter)", "retained resources"},
		{"law inventory", "law access", "duplicate law"},
		{"access(key, v, t)", "access(key, key, t)", "duplicate binding"},
		{"access(key, v, t)", "access(key, v)", "expected"},
		{"t.open ==", "t ==", "cannot compare"},
		{"t.open == ((key || v.foundKey) && v.mayEnter)", "v", "expected Bool"},
		{"v.mayEnter);\n    law", "hidden);\n    law", "unbound"},
		{"reduce enter(false", "reduce enter(unknown", "unbound"},
		{"holding(v: Visit): Turn", "holding(v: Visit): Bool", "returns Turn"},
		{"holding(v: Visit)", "holding(v: Visit, v: Visit)", "duplicate"},
		{"(held || v.foundKey) && !v.mayEnter", "held && !v.mayEnter", "law inventory fails: reduce enter(false, Visit(true, false)); got Turn(false, false)"},
	} {
		src := strings.Replace(gateService, tc.from, tc.to, 1)
		if _, err := ReadRole("change.koto", []byte(src)); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("replace %q with %q: wanted %q, got %v", tc.from, tc.to, tc.want, err)
		}
	}
	for _, tc := range []struct{ body, want string }{
		{"fn step(s:Bool,x:Bool): Bool=x;serve(false,step);", "record with a reply"},
		{"type S=A|B;type T=(answer:Bool,next:S);fn step(s:Bool,x:Bool): T=T(x,A);serve(false,step);", "successor of type Bool"},
		{"type T=(answer:Bool,next:Bool);fn step(s:Bool,x:Bool):T=T(false,false);serve(false,step){law unreachable(s,x,t)=!s;}", "reduce step(true, false)"},
		{"type B=(x:Bool,y:Bool);type C=(x:B,y:B);type D=(x:C,y:C);reduce fn f(x:D,y:D):Bool=true;serve(false,x);", "exceeds 4096 cases"},
	} {
		if _, err := ReadRole("bad.koto", []byte("role Bad {"+tc.body+"}")); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("expected %q, got %v", tc.want, err)
		}
	}
}

func TestServiceContractIsIndependent(t *testing.T) {
	const source = `role Door {
	  type Turn = (open: Bool, keep: Bool);
	  fn permit(x: Bool): Bool = x;
	  fn decide(h: Bool, x: Bool): Turn = Turn(permit(x),h);
	  serve(false, decide) {law answer(a,b,r) = r.open == permit(b);}
	}`
	old := mustRole(t, source)
	// An unconstrained part of the new decision may legitimately change.
	revised := mustRole(t, strings.Replace(source, "permit(x),h", "permit(x),!h", 1))
	if _, err := revised.WithContract(old); err != nil {
		t.Fatal(err)
	}
	if _, err := revised.WithContract(nil); err == nil {
		t.Fatal("missing reference")
	}
	for _, tc := range []struct{ from, to, want string }{
		{"= x;", "= !x;", "law answer fails"},
		{"serve(false", "serve(true", "initial state"},
	} {
		other := mustRole(t, strings.Replace(source, tc.from, tc.to, 1))
		if _, err := other.WithContract(old); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("want %s, got %v", tc.want, err)
		}
	}
	nominal := mustRole(t, `role Door {
		type Input=No|Yes;
		type Turn=(r:Bool,h:Bool);
		fn step(h:Bool,x:Input):Turn=Turn(x==Yes,h);
		serve(false,step);
	}`)
	if _, err := nominal.WithContract(old); err == nil || !strings.Contains(err.Error(), "nominal") {
		t.Fatal(err)
	}
	if _, err := old.WithContract(nominal); err == nil {
		t.Fatal("reference without laws")
	}
}

func TestServiceChangeObligations(t *testing.T) {
	const source = `role Lamp {
	  type Light = Dark | Green | Yellow | Red;
	  type Turn = (reply: Light, next: Bool);
	  fn echo(lit: Bool, x: Light): Turn = Turn(x, true);
	  serve(false, echo) {law answer(s,x,t) = t.reply == x;}
	}`
	old := mustRole(t, source)
	revised := mustRole(t, strings.Replace(source, "Turn(x, true)", "Turn(x, false)", 1))
	// The law fixes the reply but leaves the state open. The new graph
	// never reaches lit=true, even after accepting the very same Yellow.
	send := old.Code[old.Code[0].Next].No
	last := old.Code[send].Next
	wait := old.Code[last].Next
	for _, tc := range []struct {
		pc   int
		want string
	}{
		{send, "pending Light=Yellow with next state lit=true"},
		{last, "pending Light[1:2]=[false] with next state lit=true"},
		{wait, "awaiting Light with state lit=true"},
		{old.Code[wait].Next, "received Light[0:1]=[true] with state lit=true"},
	} {
		if _, _, err := old.ServiceRelocation(revised, old, tc.pc); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("address %d: want %q, got %v", tc.pc, tc.want, err)
		}
	}
}
