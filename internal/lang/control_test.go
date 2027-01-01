// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"bytes"
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func trapSource(t *testing.T) string {
	t.Helper()
	data, err := os.ReadFile("../../examples/branching/trap.koto")
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

const scopedAnswer = `resource buffer b; session ?Bool.!Bool.end;
recv Bool as withdrawn;
let answer = reset {
  let x = shift vote {
    if withdrawn { return false; }
    let accepted = resume vote(());
    return !accepted;
  };
  let accepted = false;
  return accepted;
};
send answer; close; release b; return answer;`

const nestedPrompts = `session none; return reset {
  let x = shift outer {
    let a = reset { let u = shift inner { return true; }; return false; };
    return resume outer(a);
  };
  let b = shift second { return resume second(!x); };
  return b;
};`

// The starting bit must survive every forwarded vote and the final close.
func savedVote(rounds int) string {
	session, actions := forwardingRounds(rounds)
	return "session ?Bool." + session + `end;
recv Bool as start;
return reset {
  let x = shift k { return resume k(start); };
` + actions + "close; return x; };"
}

func TestLiveContinuation(t *testing.T) {
	const rounds = 40
	e, err := lang.ReadEndpoint("relay.koto", []byte(savedVote(rounds)))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := e.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	// One initial receive. Each possible return needs one copy of the
	// relay, with a receive and two sends per round, then close and return.
	code := e.Graph(tree)
	if len(code) != 1+2*(3*rounds+2) || code[0].Kind != "receive" {
		t.Fatalf("expected two relay paths, got %d instructions", len(code))
	}
	checkRelay(t, code, code[0].Next, rounds, lang.Value{Type: lang.Bool, Bool: true})
	checkRelay(t, code, code[0].No, rounds, lang.Value{Type: lang.Bool})
}

func TestDelimitedControl(t *testing.T) {
	for _, tc := range []struct{ name, source, direct string }{
		{"post-resume", trapSource(t), "session ?Bool.?Bool.!Bool.end; recv Bool as pick; recv Bool as trap; let ok = pick != trap; send ok; close; return ok;"},
		{"skip or resume", scopedAnswer, "resource buffer b; session ?Bool.!Bool.end; recv Bool as w; send !w; close; release b; return !w;"},
		{"nearest reset", nestedPrompts, "session none; return false;"},
		{"one use per branch", `session ?Bool.end; recv Bool as bit;
			return reset { let v = shift k { if bit { return resume k(true); } else { return resume k(false); } }; close; return v; };`,
			"session ?Bool.end; recv Bool as bit; close; return bit;"},
		{"hygiene", `session none; let x = reset {
			let x = shift k { let a = true; let result = resume k(a); return a && !result; };
			let a = false; return x && a;
		}; let a = x; return a;`, "session none; return true;"},
		{"join", `resource fd a; session none;
			let (f: fd) = if true { (a) } else { (a) };
			let r = reset { let bit = shift k { return resume k(false); };
				let (b: Bool) = if bit { (false) } else { (true) }; return b; };
			release f; return r;`, "resource fd a; session none; release a; return true;"},
		{"ordinary names", "session none; let reset = true; let shift = reset; let resume = shift; return resume;", "session none; return true;"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			formatted, err := lang.Format("case.koto", []byte(tc.source))
			if err != nil {
				t.Fatal(err)
			}
			again, err := lang.Format("case.koto", formatted)
			if err != nil || !bytes.Equal(again, formatted) {
				t.Fatalf("unstable format %v\n%s", err, formatted)
			}
			graph := func(source string) []byte {
				t.Helper()
				e, err := lang.ReadEndpoint("case.koto", []byte(source))
				if err != nil {
					t.Fatal(err)
				}
				tree, out, err := e.Elaborate()
				if err != nil || out.HasSession || len(out.Resources) != 0 {
					t.Fatalf("residual %+v: %v", out, err)
				}
				code := tree.Compact()
				if _, err := lang.ReadEndpoint("case.kir", lang.EncodeImage(source, code)); err != nil {
					t.Fatal(err)
				}
				return lang.EncodeImage("", code)
			}
			if want, got := graph(tc.direct), graph(string(formatted)); !bytes.Equal(want, got) {
				t.Fatalf("want direct instructions %s, got %s", want, got)
			}
		})
	}
}

func TestInvalidControl(t *testing.T) {
	for _, tc := range []struct{ name, source, reason string }{
		{"no reset", "session none; return shift k { return true; };", "enclosing reset"},
		{"no shift", "session none; return resume k(true);", "no continuation"},
		{"twice", "session none; return reset { return shift k { let first = resume k(true); return resume k(first); }; };", "already resumed"},
		{"wrong name", "session none; return reset { return shift k { return resume other(true); }; };", "no continuation"},
		{"escape", "session none; return reset { return shift k { return k; }; };", "not a scalar"},
		{"cross reset", "session none; return reset { return shift k { return reset { return resume k(true); }; }; };", "no continuation"},
		{"hidden close", "session end; return reset { let x = shift k { if true { return resume k(()); } return true; }; close; return true; };", "pending session"},
		{"hidden receive", "session ?Bool.end; return reset { let x = shift k { return (); }; recv Bool; return (); };", "pending session"},
		{"ownership", "resource fd a; session none; return reset { release a; return (); };", "ownership"},
		{"answer type", "session none; return reset { let x = shift k { let r = resume k(()); return true; }; return (); };", "expected Bool"},
		{"hole type", "session none; return reset { let x = shift k { return resume k(()); }; return !x; };", "expected Bool"},
		{"discarded code", "session none; return reset { let x = shift k { return (); }; return missing; };", "unbound value"},
		{"name from clause", "session none; return reset { let x = shift k { let a = true; return resume k(()); }; return a; };", "unbound value"},
		{"name from reset", "session none; let x = reset { let y = true; return y; }; return y;", "unbound value"},
		{"branch input", "session none; return reset { let x = shift k { if true { return resume k(()); } return resume k(false); }; return true; };", "expected Unit"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := lang.ReadEndpoint("bad.koto", []byte(tc.source))
			if err == nil {
				_, _, err = p.Check()
			}
			if err == nil || !strings.Contains(err.Error(), tc.reason) {
				t.Fatalf("expected %q, got %v", tc.reason, err)
			}
		})
	}
}
