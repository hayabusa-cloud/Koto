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

func TestPortStorage(t *testing.T) {
	for _, tc := range []struct {
		body  string
		width int
		cells []int
	}{
		{"recv Bool as a; close; return ();", 0, []int{0}},
		{"recv Bool as a; send a; send a; recv Bool as b; close; return b;", 1, []int{0, 0}},
		{"recv Bool as a; recv Bool as b; send b; close; return a;", 2, []int{0, 1}},
		{"type T = A | B; recv Bool as a; recv Bool as b; recv T as c; close; return match(c, A: a, B: b);", 3, []int{1, 2, 0}},
	} {
		p, err := lang.ReadProtocol("-", []byte("protocol P {"+tc.body+"}"))
		if err != nil {
			t.Fatal(err)
		}
		before := p.Image()
		l := p.Storage()
		if l.Width != tc.width || !slices.Equal(l.Cells, tc.cells) || !bytes.Equal(before, p.Image()) {
			t.Errorf("%s produced %+v", tc.body, l)
		}
	}
}

func TestPortOrdinals(t *testing.T) {
	b, err := os.ReadFile("../../examples/ports/court.koto")
	if err != nil {
		t.Fatal(err)
	}
	p, err := lang.ReadProtocol("court.koto", b)
	if err != nil {
		t.Fatal(err)
	}
	a := p.Code[2]
	if p.Code[0].Size != 7 || a.Size != 3 || a.Key() != "send.Move.packet" {
		t.Fatal(a)
	}
	for i, want := range []uint32{0, 0, 0, 1, 1, 2, 2} {
		if got := a.Value.Eval([]uint32{uint32(i)}); got != want {
			t.Fatalf("%d -> %d, want %d", i, got, want)
		}
	}
	if formatted, err := lang.Format("-", b); err != nil || !bytes.Equal(formatted, b) {
		t.Fatal(err, string(formatted))
	}
	image := p.Image()
	q, err := lang.ReadProtocol("court.kir", image)
	if err != nil || !bytes.Equal(q.Image(), image) {
		t.Fatal(err)
	}
	bad := bytes.Replace(image, []byte(`"Size":7`), []byte(`"Size":8`), 1)
	if _, err := lang.ReadProtocol("court.kir", bad); err == nil {
		t.Fatal("accepted a changed ordinal bound")
	}
}

func TestPortLetScope(t *testing.T) {
	// The payload is a Bool in the Pick arm. Only the result is a Signal.
	const source = `protocol Vote {
  type Action = Pick(Bool) | Pass;
  type Signal = Wait | Go;
  recv Action as action;
  let signal = match(action, Pick(%[1]s): choose[%[1]s, false: Wait, true: Go], Pass: Wait);
  send signal;
  close;
  return signal;
}`
	read := func(name string) *lang.Protocol {
		t.Helper()
		p, err := lang.ReadProtocol("vote.koto", fmt.Appendf(nil, source, name))
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	p := read("signal")
	if p.Certificate() != read("bit").Certificate() {
		t.Fatal("renaming the payload changed the normalized protocol")
	}
	for i, want := range []uint32{0, 1, 0} {
		for _, pc := range []int{1, 3} {
			if got := p.Code[pc].Value.Eval([]uint32{uint32(i)}); got != want {
				t.Fatalf("input %d at %s: got %d, want %d", i, p.Code[pc].Op, got, want)
			}
		}
	}
}

func TestPortTypes(t *testing.T) {
	for _, body := range []string{
		"type T = One | One; close; return One;",
		"type T = (p: Bool, p: Unit); close; return ();",
		"type T = Node(T); close; return ();",
		"type T = A | B(Bool); close; return B;",
		"type T = A | B(Bool); close; return B(true, false);",
		"type T = A | B(Bool); close; return match(A,A: true,B: false);",
		"type T = A | B; close; return match(A,B: true,A: false);",
		"type T = A | B; close; return match(A,A(x): x,B: false);",
		"type T = A | B; close; return match(A,A: (), B: true);",
		"type T = A | B; close; return match(A,A: true);",
		"type T = A | B(Bool); close; return match(A,A: true,B(x): x.missing);",
		"type T = A | B(Bool); let a = match(A,A: true,B(x): x); close; return x;",
		"type T = A | B(Bool); let x = match(A,A: x,B(x): x); close; return x;",
		"type T = A | B(Bool); let x = true; close; return match(A,A: x,B(x): x);",
		"recv Bool as x; let x = false; close; return x;",
		"type T = (p: Bool); close; return T(());",
		"type T = (p: Bool); close; return T(true, false);",
		"recv Bool as x; close; return x(false);",
		"recv Missing as x; close; return x;",
		"send Pending(true); close; return ();",
		"acquire buffer a; send true using a; close; return ();",
		"accept buffer a; delegate a; release a; close; return ();",
		"resource buffer a; delegate a; acquire buffer a; close; release a; return ();",
		"resource fd a; delegate a; send () using a; close; return ();",
		"close; recv Bool as x; return x;",
		"send true; return ();",
	} {
		source := []byte("protocol P {" + body + "}")
		formatted, err := lang.Format("-", source)
		if err != nil {
			t.Errorf("format %q: %v", body, err)
			continue
		}
		checkFormatting(t, source, formatted)
		if _, err := lang.ReadProtocol("-", formatted); err == nil {
			t.Errorf("admitted %q", body)
		}
	}
}

func TestProtocolSyntaxErrors(t *testing.T) {
	for _, body := range []string{
		"type T = (p Bool); close; return ();",
		"type T = A | ; close; return ();",
		"resource x; close; return ();",
		"send T(true,); close; return ();",
		"recv Bool as x; close; return match(x, false: true, true false);",
		"close; return x.;",
		"close return ();",
		"close;",
		"close; return (); send true;",
	} {
		if _, err := lang.Format("-", []byte("protocol P {"+body+"}")); err == nil {
			t.Errorf("formatted malformed protocol %q", body)
		}
	}
}

func TestPortCardinality(t *testing.T) {
	var fields []string
	for i := range 32 {
		fields = append(fields, fmt.Sprintf("x%d: Bool", i))
	}
	if _, err := lang.ReadProtocol("-", []byte("protocol P {type T = ("+strings.Join(fields, ",")+"); close; return ();}")); err == nil {
		t.Fatal("accepted a product with 2^32 inhabitants")
	}
}

func TestPortProductAndNestedSum(t *testing.T) {
	const source = "protocol P {type Pair = (first: Bool, second: Bool); type Sum = Zero | PairOf(Pair) | Other; recv Sum as x; send match(x, Zero: false, PairOf(z): z.second, Other: true); close; return PairOf(Pair(true, false));}"
	p, err := lang.ReadProtocol("-", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	for i, want := range []uint32{0, 0, 1, 0, 1, 1} {
		if v := p.Code[1].Value.Eval([]uint32{uint32(i)}); v != want {
			t.Fatal(i, v)
		}
	}
	if p.Code[3].Value.Eval(nil) != 3 {
		t.Fatal("wrong product order")
	}
}

func FuzzProtocol(f *testing.F) {
	f.Add("type T = A | B(Bool); recv T as x; close; return match(x, A: false, B(y): y);")
	f.Add("acquire buffer x; delegate x; close; return ();")
	f.Fuzz(func(t *testing.T, body string) {
		in := []byte("protocol P {" + body + "}")
		if p, err := lang.ReadProtocol("-", in); err == nil {
			if _, err := lang.ReadProtocol("p.kir", p.Image()); err != nil {
				t.Fatal(err)
			}
			_ = p.Certificate()
		}
	})
}
