// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"encoding/json"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
)

func TestOutstandingPermissions(t *testing.T) {
	p := lang.Endpoint{Program: program(t, "resource buffer payload; session none; release payload; return ();")}
	type row = map[string]any
	u := trace.Key{Token: 7, Generation: 1}
	v := trace.Key{Token: 7, Generation: 2}
	aux := trace.Key{Token: 8, Generation: 1}
	binding := []byte(`{"resource":"payload","routes":[{"class":"read","all":["east","west"]}]}`)
	all := []row{{"token": u.Token, "generation": u.Generation, "loans": []string{"payload"}, "class": "read"}, {"token": v.Token, "generation": v.Generation, "loans": []string{"payload"}, "class": "read"}, {"token": aux.Token, "generation": aux.Generation, "loans": []string{}}}
	grant := func(site string, q trace.Key) row { return row{"op": "grant", "after": 0, "site": site, "key": q} }
	seal := func(site string) row { return row{"op": "seal", "after": 0, "site": site} }
	report := func(site string, keys ...trace.Key) row {
		return row{"op": "report", "after": 0, "site": site, "keys": append([]trace.Key{}, keys...)}
	}
	phys := func(op string, q trace.Key) row {
		e := row{"kind": op, "token": q.Token, "generation": q.Generation}
		if op == "cqe" {
			e["more"] = false
		}
		return e
	}
	disposition := func(op string, gap int, q trace.Key) row { return row{"op": op, "after": gap, "key": q} }
	poll := row{"kind": "poll", "control": "ok", "progress": 0}
	overlap := []row{grant("east", u), seal("east"), report("east", u), grant("west", u), seal("west"), report("west", u)}
	disjoint := []row{grant("east", u), seal("east"), report("east", u), grant("west", v), seal("west"), report("west", v)}
	anotherRoute := []byte(`{"resource":"payload","routes":[{"class":"read","all":["east","west"]},{"class":"read","all":["north"]}]}`)
	check := func(t *testing.T, contract []byte, permissions, events []row) (trace.Result, error) {
		t.Helper()
		data, err := json.Marshal(row{"requests": all, "permissions": permissions, "events": events})
		if err != nil {
			t.Fatal(err)
		}
		return trace.CheckAdmission(p, data, contract)
	}
	for _, tc := range []struct {
		name string
		b    []byte
		m, e []row
		err  string
	}{
		{"disjoint", binding, disjoint, []row{poll, phys("admit", aux), phys("cqe", aux)}, ""},
		{"joint", binding, overlap, []row{poll}, "generation=1"},
		{"terminal delivered", binding, append(append([]row{}, overlap...), disposition("learn", 2, u)), []row{phys("admit", u), phys("cqe", u), poll}, ""},
		{"unknown terminal", binding, append(append([]row{}, overlap...), disposition("learn", 0, u)), []row{poll}, "no terminal or withdrawal"},
		{"unsent terminal", binding, overlap, []row{phys("admit", u), phys("cqe", u), poll}, "generation=1"},
		{"wrong generation", binding, overlap, []row{phys("admit", v)}, "no usable admission route"},
		{"withdraw before submit", binding, append(append([]row{}, overlap...), disposition("withdraw", 0, u), disposition("learn", 0, u)), []row{poll}, ""},
		{"withdraw after submit", binding, append(append([]row{}, overlap...), disposition("withdraw", 1, u)), []row{phys("admit", u)}, "withdrawal follows physical admission"},
		{"missing route", anotherRoute, disjoint, []row{poll}, "fresh"},
		{"fresh forever", []byte(`{"resource":"payload","routes":[{"class":"read","all":[]}]}`), nil, []row{poll}, "fresh"},
		{"empty report blocks whole route", binding, []row{seal("east"), report("east")}, []row{poll}, ""},
		{"false seal", binding, []row{report("east")}, []row{poll}, "differs from the sealed grants"},
		{"omitted grant", binding, []row{grant("east", u), seal("east"), report("east")}, []row{poll}, "differs from the sealed grants"},
		{"new grant after seal", binding, []row{seal("east"), grant("east", u)}, []row{}, "has sealed"},
		{"permuted report", binding, []row{grant("east", u), grant("east", v), seal("east"), report("east", u, v), report("east", v, u), seal("west"), report("west")}, []row{poll}, ""},
		{"wrong loan inventory", []byte(`{"resource":"payload","routes":[]}`), nil, []row{poll}, "binding class"},
		{"missing contract", nil, disjoint, []row{poll}, "independent -admission"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			result, err := check(t, tc.b, tc.m, tc.e)
			if tc.err != "" {
				if err == nil || !strings.Contains(err.Error(), tc.err) {
					t.Fatalf("wanted %q, got %v", tc.err, err)
				}
				return
			}
			if err != nil || result.Admission == nil || result.Admission.Obstacle != nil || !result.SourceDone {
				t.Fatalf("%+v, %v", result, err)
			}
		})
	}
	// The retiree sees the first delivered report in wire order. A retransmission
	// can permute it without changing which witness the retiree already holds.
	ordered := []row{grant("east", u), grant("east", v), seal("east"), report("east", u, v), report("east", v, u)}
	snapshot, err := check(t, binding, ordered, []row{})
	if err != nil || snapshot.Admission == nil || snapshot.Admission.Obstacle == nil || snapshot.Admission.Obstacle.Key == nil || *snapshot.Admission.Obstacle.Key != u {
		t.Fatalf("first reported key should be %v, got %+v (%v)", u, snapshot.Admission, err)
	}

	for _, edit := range []struct {
		route string
		reuse bool
	}{
		{`{"class":"read","all":["east","west","index"]}`, true},
		{`{"class":"read","all":["east"]}`, false},
	} {
		revised := []byte(strings.TrimSuffix(string(binding), "}") + `,"add":[` + edit.route + "]}")
		rep, err := check(t, revised, overlap, []row{})
		if err != nil || rep.Admission == nil || rep.Admission.GuardReused == nil || *rep.Admission.GuardReused != edit.reuse {
			t.Fatalf("edit %s: %+v, %v", edit.route, rep.Admission, err)
		}
	}

	result, err := check(t, binding, overlap, []row{})
	if err != nil || result.Admission == nil || result.Admission.Obstacle == nil || result.Admission.Obstacle.Key == nil || *result.Admission.Obstacle.Key != u {
		t.Fatal(result.Admission, err)
	}
}
