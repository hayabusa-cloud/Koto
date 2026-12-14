// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"bytes"
	"fmt"
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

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

func TestPortTypes(t *testing.T) {
	for _, body := range []string{
		"type T = One | One; close; return One;",
		"type T = (p: Bool, p: Unit); close; return ();",
		"type T = Node(T); close; return ();",
		"type T = A | B; close; return match(A,A: (), B: true);",
		"type T = A | B; close; return match(A,A: true);",
		"type T = A | B(Bool); close; return match(A,A: true,B(x): x.missing);",
		"type T = A | B(Bool); let a = match(A,A: true,B(x): x); close; return x;",
		"type T = (p: Bool); close; return T(());",
		"acquire buffer a; send true using a; close; return ();",
		"accept buffer a; delegate a; release a; close; return ();",
		"resource buffer a; delegate a; acquire buffer a; close; release a; return ();",
		"resource fd a; delegate a; send () using a; close; return ();",
		"close; recv Bool as x; return x;",
		"send true; return ();",
	} {
		if _, err := lang.ReadProtocol("-", []byte("protocol P {"+body+"}")); err == nil {
			t.Error(body)
		}
	}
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
			_ = p.Certificate(nil)
		}
	})
}
