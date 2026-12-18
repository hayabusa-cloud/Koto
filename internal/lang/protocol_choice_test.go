// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"bytes"
	"fmt"
	"math/bits"
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestChoiceIntersections(t *testing.T) {
	// Every triple of nonempty subsets. The reverse order in each row
	// makes picking the first written alternative observably wrong.
	for a := 1; a < 8; a++ {
		for b := 1; b < 8; b++ {
			for c := 1; c < 8; c++ {
				var rows []string
				for _, mask := range []int{a, b, c} {
					var options []string
					for i := 2; i >= 0; i-- {
						if mask&(1<<i) != 0 {
							options = append(options, string("ABC"[i]))
						}
					}
					rows = append(rows, "(): "+strings.Join(options, " | "))
				}
				source := "protocol P { type T = A | B | C; close; return choose[(),\n" + strings.Join(rows, ",\n") + "]; }"
				p, err := lang.ReadProtocol("-", []byte(source))
				if common := a & b & c; common == 0 {
					if err == nil || !strings.Contains(err.Error(), "no common answer") {
						t.Fatalf("%s: %v", source, err)
					}
					checkConflict(t, []int{a, b, c}, err.Error())
				} else if err != nil || p.Code[1].Value.Eval(nil) != uint32(bits.TrailingZeros(uint(common))) {
					t.Fatalf("%s: wrong decision, %v", source, err)
				}
			}
		}
	}
}

// Independently check the reported rows as bit sets. Their intersection
// must be empty, and dropping any one must admit its named answer.
func checkConflict(t *testing.T, rows []int, report string) {
	t.Helper()
	var listed, answers []int
	common := 7
	for _, line := range strings.Split(report, "\n")[1:] {
		var pos int
		var tag rune
		if _, err := fmt.Sscanf(line, "  %d:1 excludes %c", &pos, &tag); err != nil ||
			pos < 2 || pos > len(rows)+1 || tag < 'A' || tag > 'C' {
			t.Fatalf("invalid witness %q in %s", line, report)
		}
		listed = append(listed, rows[pos-2])
		answers = append(answers, 1<<(tag-'A'))
		common &= rows[pos-2]
	}
	if common != 0 {
		t.Fatalf("reported rows allow %03b: %s", common, report)
	}
	for i, answer := range answers {
		for j, row := range listed {
			if (row&answer == 0) != (i == j) {
				t.Fatalf("answer %03b must be excluded only by row %d: %s", answer, i, report)
			}
		}
	}
}

func TestChoiceConflict(t *testing.T) {
	source := `protocol Exit {
  type Route = East | North | West;
  recv Bool as eastClosed;
  let route = choose[eastClosed,
    false: East | North | West,
    true: West | North,
    false: North | West,
    false: North | North,
    false: West];
  send route;
  close;
  return route;
}`
	_, err := lang.ReadProtocol("exit.koto", []byte(source))
	const want = "no common answer for view false\n  8:5 excludes West\n  9:5 excludes North"
	if err == nil || !strings.HasSuffix(err.Error(), want) {
		t.Fatalf("expected only the two incompatible rows, got %v", err)
	}
}

func TestChoiceLowering(t *testing.T) {
	for _, tc := range []struct {
		body  string
		want  []uint32
		cells int
	}{
		{"recv Bool as v; close; return choose[v, true: true | false, false: false];", []uint32{0, 0}, 0},
		{"type T = A | B | C | D | E; recv T as v; close; return choose[v, C: B, B: A, A: A, D: A, E: D];", []uint32{0, 0, 1, 0, 3}, 1},
		{"type T = First(Bool) | Saved(Bool); recv T as x; close; return match(x, First(v): choose[v, false: true, true: false], Saved(w): w);", []uint32{1, 0, 0, 1}, 1},
		{"recv Bool as choose; close; return choose[choose[choose, true: false, false: true], true: false, false: true];", []uint32{0, 1}, 1},
		{"type T = choose(Bool); recv Bool as v; close; return choose(v);", []uint32{0, 1}, 1},
	} {
		src, err := lang.Format("-", []byte("protocol P { "+tc.body+" }"))
		if err != nil {
			t.Fatal(err)
		}
		p, err := lang.ReadProtocol("-", src)
		if err != nil {
			t.Fatal(err)
		}
		q, err := lang.ReadProtocol("p.kir", p.Image())
		if err != nil || !bytes.Equal(q.Image(), p.Image()) || q.Certificate() != p.Certificate() {
			t.Fatalf("image drift for %s: %v", src, err)
		}
		if len(q.Code) != 3 || q.Storage().Width != tc.cells {
			t.Fatalf("unexpected call or register for %s", src)
		}
		for i, want := range tc.want {
			if got := q.Code[2].Value.Eval([]uint32{uint32(i)}); got != want {
				t.Fatalf("%s: input %d selected %d, want %d", src, i, got, want)
			}
		}
	}
}

func TestChoiceRejected(t *testing.T) {
	for _, tc := range []struct{ view, rows, reason string }{
		{"v", "false: A", "missing view true"},
		{"v", "false: A, true: false", "expected a T answer"},
		{"v", "false: v, true: A", "payload-free sum"},
		{"v", "false: Some, true: Some", "payload-free sum"},
		{"v", "false: Empty, true: Empty", "payload-free sum"},
		{"v", "false: A, B: B", "expected a Bool view"},
		{"v", "false: A, true: ", "identifier"},
		{"Some(v)", "Some: A, Empty: B", "payload-free view"},
		{"()", "(): A | B,\n(): A | C,\n(): A | B | C,\n(): B | C", "2:1 excludes B\n  4:1 excludes A"},
	} {
		src := fmt.Sprintf("protocol P { type T = A | B | C; type U = Some(Bool) | Empty; recv Bool as v; close; return choose[%s, %s]; }", tc.view, tc.rows)
		if _, err := lang.ReadProtocol("-", []byte(src)); err == nil || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%s: want %s, got %v", src, tc.reason, err)
		}
	}
}

func TestChoiceCertificate(t *testing.T) {
	requireLean(t)
	src, err := os.ReadFile("../../examples/ports/exit.koto")
	if err != nil {
		t.Fatal(err)
	}
	p, err := lang.ReadProtocol("exit.koto", src)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := verify.Check(t.Context(), p.Certificate()); err != nil {
		t.Fatal(err)
	}
	// The return still uses the right tree. Replacing only the send with
	// East agrees on the open route and violates the closed route.
	send := p.Code[1].Value
	p.Code[1].Value = &lang.Word{Op: "lit"}
	if _, err := verify.Check(t.Context(), p.Certificate()); err == nil || !strings.Contains(err.Error(), "Choice.aligned") {
		t.Fatalf("expected rejection of a detached send, got %v", err)
	}
	p.Code[1].Value = send
	// West is well typed and allowed when east is closed, but North
	// precedes it. The certificate checks the actual word used by send.
	p.Code[1].Value.Args[2].N = 2
	if _, err := verify.Check(t.Context(), p.Certificate()); err == nil || !strings.Contains(err.Error(), "Choice.checked") {
		t.Fatalf("expected rejection of a later answer, got %v", err)
	}
}
