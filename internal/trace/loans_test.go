// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
)

// Independently enumerate all fixed tables for two overlapping keys and
// two resources, including containment and both orders of retirement.
func TestLoanInference(t *testing.T) {
	role, err := lang.ReadRole("pair.koto", []byte(`role Pair {
  resource buffer a;
  resource buffer b;
  session !Bool.?Bool.repeat;
  start Play();
  state Play() {
    send true;
    recv Bool as again;
    if again { become Play(); }
    else { close; release a; release b; return (); }
  }
}`))
	if err != nil || role == nil {
		t.Fatalf("role: %v", err)
	}
	names := [][]string{{}, {"a"}, {"b"}, {"a", "b"}}
	// Reverse the input order to test normalization to source order.
	reading := []string{`[]`, `["a"]`, `["b"]`, `["b","a"]`}
	for first := 1; first <= 2; first++ {
		for mask := range 64 {
			x, y, z := mask&3, (mask>>2)&3, mask>>4
			data := fmt.Sprintf(`{"requests":[{"token":1,"generation":1},{"token":2,"generation":1}],
  "events":[{"kind":"admit","token":1,"generation":1},
            {"kind":"admit","token":2,"generation":1},
            {"kind":"cqe","token":%d,"generation":1,"more":false},
            {"kind":"cqe","token":%d,"generation":1,"more":false}],
  "busy":[[],%s,%s,%s,[]]}`, first, 3-first, reading[x], reading[y], reading[z])
			var possible [2]int
			required := [2]int{3, 3}
			exists := false
			for a := range 4 {
				for b := range 4 {
					assignment := [2]int{a, b}
					if a != x || a|b != y || assignment[2-first] != z {
						continue
					}
					exists = true
					for i, row := range assignment {
						possible[i] |= row
						required[i] &= row
					}
				}
			}
			r, err := trace.CheckRole(role, []byte(data))
			if !exists {
				if err == nil || !strings.Contains(err.Error(), "no fixed loan assignment") {
					t.Fatalf("expected impossible reading: %v\n%s", err, data)
				}
				continue
			}
			if err != nil || r.Inventory == nil || len(r.Inventory.Rows) != 2 {
				t.Fatalf("missing rows: %v\n%s", err, data)
			}
			for i, row := range r.Inventory.Rows {
				if row.Token != uint64(i+1) || row.Generation != 1 ||
					!slices.Equal(row.Possible, names[possible[i]]) ||
					!slices.Equal(row.Required, names[required[i]]) {
					t.Fatalf("row %+v, want possible %v required %v\n%s", row, names[possible[i]], names[required[i]], data)
				}
			}
		}
	}
}

func TestLoanReadings(t *testing.T) {
	role := roundRole(t)
	// The provider can reuse token 7 after capture. The original terminal
	// has not been delivered yet. Only the new generation uses the banner.
	const input = `{"requests":[{"token":7,"generation":1},{"token":7,"generation":2}],
 "events":[{"kind":"admit","token":7,"generation":1},
           {"kind":"admit","token":7,"generation":2},
           {"kind":"result","token":7,"generation":2},
           {"kind":"cancel","token":7,"generation":2},
           {"kind":"cqe","capture":0},
           {"kind":"cqe","capture":1}],
 "captures":[{"after":1,"notices":[{"token":7,"more":false}]},
             {"after":4,"notices":[{"token":7,"more":true}]}],
 "busy":[[],[],["banner"],["banner"],["banner"],["banner"],["banner"]]}`
	r, err := trace.CheckRole(role, []byte(input))
	if err != nil || r.Inventory == nil || len(r.Inventory.Rows) != 2 ||
		len(r.Inventory.Rows[0].Possible) != 0 || !slices.Equal(r.Inventory.Rows[1].Required, []string{"banner"}) ||
		len(r.Live) != 1 || r.Live[0].Generation != 2 {
		t.Fatalf("inventory %+v, live %v, error %v", r.Inventory, r.Live, err)
	}
	for _, tc := range []struct{ from, to, want string }{
		{`"busy":[[],`, `"busy":[`, "initial reading"},
		{`["banner"]`, `["lost"]`, "unknown resource"},
		{`["banner"]`, `["banner","banner"]`, "duplicate resource"},
		{`"generation":1`, `"generation":1,"loans":[]`, "omit loans"},
		{`"busy":[[],`, `"busy":[["banner"],`, "busy[0]"},
		{`["banner"],["banner"]`, `["banner"],[]`, "no fixed loan assignment"},
		{`"token":7,"generation":2}]`, `"token":9,"generation":2}]`, "undeclared request"},
		{`"admit","token":7`, `"admit"`, "require token and generation"},
	} {
		bad := strings.Replace(input, tc.from, tc.to, 1)
		if _, err := trace.CheckRole(role, []byte(bad)); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("replace %s: want %q, got %v", tc.from, tc.want, err)
		}
	}
	for _, tc := range []struct{ data, want string }{
		{`{"requests":[],"events":[{"kind":"admit"}],"busy":[[],[]]}`, "missing request identity"},
		{`{"requests":[],"events":[],"owner_events":[],"busy":[[],[]]}`, "initial reading"},
	} {
		if _, err := trace.CheckRole(role, []byte(tc.data)); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("want %q, got %v", tc.want, err)
		}
	}
}

func TestOwnerLoanReadings(t *testing.T) {
	const input = `{"requests":[{"token":7,"generation":1}],
 "events":[{"kind":"poll","progress":1,"control":"ok"},
           {"kind":"poll","progress":0,"control":"ok","value":false},
           {"kind":"poll","progress":0,"control":"ok"},
           {"kind":"poll","progress":0,"control":"wouldBlock"},
           {"kind":"poll","progress":0,"control":"ok"}],
 "owner_events":[{"kind":"admit","token":7,"generation":1},
                 {"kind":"cqe","token":7,"generation":1,"more":false},
                 {"kind":"release","resource":"banner"}],
 "busy":[[],["banner"],[],[]]}`
	role := roundRole(t)
	r, err := trace.CheckRole(role, []byte(input))
	if err != nil || !r.SourceDone || r.Inventory == nil || len(r.Inventory.Rows) != 1 ||
		!slices.Equal(r.Inventory.Rows[0].Required, []string{"banner"}) {
		t.Fatalf("owner history: inventory %+v, live %v, error %v", r.Inventory, r.Live, err)
	}
	early := strings.Replace(input, `[],["banner"],[],[]`, `[],["banner"],["banner"],[]`, 1)
	if _, err := trace.CheckRole(role, []byte(early)); err == nil || !strings.Contains(err.Error(), "busy[2]") {
		t.Fatalf("terminal left its only loan busy: %v", err)
	}
}
