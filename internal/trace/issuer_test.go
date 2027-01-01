// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func TestIssuedAndDelivered(t *testing.T) {
	src, err := os.ReadFile("../../examples/execution/testdata/issuer.go")
	if err != nil {
		t.Fatal(err)
	}
	log, err := os.ReadFile("../../examples/execution/issued.json")
	if err != nil {
		t.Fatal(err)
	}
	model, err := refine.ReadIssuer(refine.Source{Path: "issuer.go", Data: src})
	if err != nil {
		t.Fatal(err)
	}
	ep := endpoint(t, releaseSource)
	withGuard := func(t *testing.T, body string) *refine.Issuer {
		t.Helper()
		revised := bytes.Replace(src, []byte(`if !east || grants["west"][key]`), []byte(body), 1)
		issuer, err := refine.ReadIssuer(refine.Source{Path: "guard.go", Data: revised})
		if err != nil {
			t.Fatal(err)
		}
		return issuer
	}
	checkProof := func(t *testing.T, certificate string) {
		t.Helper()
		if _, err := verify.InspectToolchain(t.Context()); err != nil {
			if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
				t.Fatal(err)
			}
			t.Skip(err)
		}
		if _, err := verify.Check(t.Context(), certificate); err != nil {
			t.Fatal(err)
		}
	}
	t.Run("shared grant aliases", func(t *testing.T) {
		// Each layer reuses a two-site decision in different continuations.
		var body strings.Builder
		const depth = 9
		fmt.Fprintln(&body, `gate0 := east || grants["west"][key]`)
		for i := 1; i <= depth; i++ {
			fmt.Fprintf(&body, "gate%d := (gate%d || east) && gate%d\n", i, i-1, i-1)
		}
		fmt.Fprintf(&body, `if !gate%d || grants["closed"][key]`, depth)
		issuer := withGuard(t, body.String())
		entry := issuer.Entries[0]
		for mask := range 8 {
			grants := map[string]bool{"east": mask&1 != 0, "west": mask&2 != 0, "closed": mask&4 != 0}
			want := "refuse"
			if (grants["east"] || grants["west"]) && !grants["closed"] {
				want = "borrow"
			}
			if got := entry.Eval(func(site string) bool { return grants[site] }); got != want {
				t.Errorf("delivered %v: got %s, want %s", grants, got, want)
			}
		}
		result, err := trace.Check(ep, []byte(`{"requests":[],"events":[]}`), trace.Options{Issuers: []*refine.Issuer{issuer}})
		if err != nil {
			t.Fatal(err)
		}
		if first := result.Admission.Obstacle; first == nil || !slices.Equal(first.All, []string{"east"}) {
			t.Fatalf("first obstacle = %v, want East", first)
		}
		if n := strings.Count(result.Certificate, "Issuer.SharedCode := .test "); n != 3 {
			t.Fatalf("got %d grant tests, want one per site", n)
		}
	})
	t.Run("repeated grant checks", func(t *testing.T) {
		// Fifteen checks have 2^15 syntactic paths to the write, but only
		// two can occur with one stable delivery state.
		const either = `(east || grants["west"][key])`
		issuer := withGuard(t, "if !("+strings.Repeat(either+" && ", 14)+either+")")
		result, err := trace.Check(ep, []byte(`{"requests":[],"events":[]}`), trace.Options{Issuers: []*refine.Issuer{issuer}})
		if err != nil {
			t.Fatal(err)
		}
		routes := result.Admission.Derived.Routes
		if len(routes) != 2 || !slices.Equal(routes[0].All, []string{"east"}) || !slices.Equal(routes[1].All, []string{"west"}) {
			t.Fatalf("expected East followed by West, got %v", routes)
		}
		checkProof(t, result.Certificate)
	})
	t.Run("same continuation after either grant answer", func(t *testing.T) {
		// Each extra condition still reads its site. East has already
		// answered, so both outcomes lead to the same continuation.
		const depth = 12
		var body strings.Builder
		body.WriteString(`if !east || grants["west"][key]`)
		want := []string{"east", "west"}
		for i := range depth {
			site := fmt.Sprintf("class%d", i)
			fmt.Fprintf(&body, ` || (grants[%q][key] && !east)`, site)
			want = append(want, site)
		}
		issuer := withGuard(t, body.String())
		var reads []string
		out := issuer.Entries[0].Eval(func(site string) bool {
			reads = append(reads, site)
			return site != "west"
		})
		if out != "borrow" || !slices.Equal(reads, want) {
			t.Fatalf("got %s after reading %v, want borrow after %v", out, reads, want)
		}
		result, err := trace.Check(ep, log, trace.Options{Issuers: []*refine.Issuer{issuer}})
		if err != nil {
			t.Fatal(err)
		}
		if routes := result.Admission.Derived.Routes; len(routes) != 1 || !slices.Equal(routes[0].All, []string{"east"}) {
			t.Fatalf("want just East, got %v", routes)
		}
		if n := strings.Count(result.Certificate, "Issuer.SharedCode := .shared "); n != depth {
			t.Fatalf("got %d shared tests, want %d", n, depth)
		}
		checkProof(t, result.Certificate)
	})
	t.Run("separately written continuations", func(t *testing.T) {
		// Once East has granted, both branches check the same hold.
		// The final two West tests have opposite exits and must stay distinct.
		const depth = 12
		var body strings.Builder
		fmt.Fprintln(&body, `if !east { return 0, nil, iox.ErrWouldBlock }`)
		for i := range depth {
			fmt.Fprintf(&body, `if grants["group%[1]d"][key] {
				if grants["hold%[1]d"][key] { return 0, nil, iox.ErrWouldBlock }
			} else if !east || grants["hold%[1]d"][key] { return 0, nil, iox.ErrWouldBlock }
			`, i)
		}
		body.WriteString(`guest := grants["guest"][key]
		allow := (guest && grants["west"][key]) || (!guest && !grants["west"][key])
		if !allow`)
		issuer := withGuard(t, body.String())
		for mask := range 8 {
			grants := map[string]bool{
				"east": true, "guest": mask&1 != 0, "west": mask&2 != 0, "hold7": mask&4 != 0,
			}
			want := "refuse"
			if !grants["hold7"] && grants["guest"] == grants["west"] {
				want = "borrow"
			}
			if got := issuer.Entries[0].Eval(func(site string) bool { return grants[site] }); got != want {
				t.Fatalf("delivered %v: got %s, want %s", grants, got, want)
			}
		}
		result, err := trace.Check(ep, log, trace.Options{Issuers: []*refine.Issuer{issuer}})
		if err != nil {
			t.Fatal(err)
		}
		if n := strings.Count(result.Certificate, "Issuer.SharedCode := .shared "); n != depth {
			t.Fatalf("got %d shared tests, want %d", n, depth)
		}
		checkProof(t, result.Certificate)
	})
	t.Run("conditional grant reads", func(t *testing.T) {
		// After East answers, each group still controls whether its
		// block is read. Only West can still prevent the submission.
		var body strings.Builder
		fmt.Fprintln(&body, `if !east { return 0, nil, iox.ErrWouldBlock }`)
		for i := range 12 {
			fmt.Fprintf(&body, `if grants["group%[1]d"][key] && grants["blocked%[1]d"][key] && !east {
				return 0, nil, iox.ErrWouldBlock
			}
			`, i)
		}
		body.WriteString(`if grants["west"][key]`)
		issuer := withGuard(t, body.String())
		entry := issuer.Entries[0]
		for _, west := range []bool{false, true} {
			var blocks []string
			got := entry.Eval(func(site string) bool {
				if strings.HasPrefix(site, "blocked") {
					blocks = append(blocks, site)
				}
				return site == "east" || site == "group7" || site == "blocked7" || site == "west" && west
			})
			want := "borrow"
			if west {
				want = "refuse"
			}
			if got != want || !slices.Equal(blocks, []string{"blocked7"}) {
				t.Fatalf("west=%t: got %s after checking %v", west, got, blocks)
			}
		}
		if len(entry.Routes) != 1 || !slices.Equal(entry.Routes[0], []string{"east"}) {
			t.Fatalf("want only East, got %v", entry.Routes)
		}
		result, err := trace.Check(ep, log, trace.Options{Issuers: []*refine.Issuer{issuer}})
		if err != nil {
			t.Fatal(err)
		}
		checkProof(t, result.Certificate)
	})
	t.Run("grant reused across other sites", func(t *testing.T) {
		var body strings.Builder
		const depth = 12
		fmt.Fprintln(&body, `gate0 := east || grants["west"][key]
			blocked := grants["blocked"][key]
			override := grants["override"][key]`)
		for i := 1; i <= depth; i++ {
			fmt.Fprintf(&body, "gate%d := (!blocked && gate%d) || (override && gate%d)\n", i, i-1, i-1)
		}
		fmt.Fprintf(&body, `if !gate%d || grants["closed"][key]`, depth)
		entry := withGuard(t, body.String()).Entries[0]
		for mask := range 32 {
			grants := map[string]bool{
				"east": mask&1 != 0, "west": mask&2 != 0, "blocked": mask&4 != 0,
				"override": mask&8 != 0, "closed": mask&16 != 0,
			}
			want := "refuse"
			if (grants["east"] || grants["west"]) && (!grants["blocked"] || grants["override"]) && !grants["closed"] {
				want = "borrow"
			}
			seen := map[string]bool{}
			got := entry.Eval(func(site string) bool {
				if seen[site] {
					t.Fatalf("read %q twice with grants %v", site, grants)
				}
				seen[site] = true
				return grants[site]
			})
			if got != want {
				t.Errorf("delivered %v: got %s, want %s", grants, got, want)
			}
		}
		if len(entry.Routes) != 2 || !slices.Equal(entry.Routes[0], []string{"east"}) || !slices.Equal(entry.Routes[1], []string{"west"}) {
			t.Fatalf("expected East followed by West, got %v", entry.Routes)
		}
	})
	t.Run("replay derived binding", func(t *testing.T) {
		// The old write is still in flight when the replacement stops accepting Archive calls.
		revised := bytes.Replace(src, []byte(`!east || grants["west"][key]`), []byte(`!east || east`), 1)
		next, err := refine.ReadIssuer(refine.Source{Path: "next.go", Data: revised})
		if err != nil {
			t.Fatal(err)
		}
		overlap := bytes.Replace(log, []byte(`{"after": 3`), []byte(`{"after": 2, "op": "install"}, {"after": 3`), 1)
		replay := func(events []byte, versions ...*refine.Issuer) {
			t.Helper()
			opts := trace.Options{Issuers: versions}
			result, err := trace.Check(ep, events, opts)
			if err != nil {
				t.Fatal(err)
			}
			opts.Admission, err = json.Marshal(result.Admission.Derived)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := trace.Check(ep, events, opts); err != nil {
				t.Fatalf("cannot replay derived binding %s: %v", opts.Admission, err)
			}
		}
		replay(log, model)
		replay(overlap, model, next)
	})
	check := func(events, claim []byte) error {
		_, err := trace.Check(ep, events, trace.Options{Admission: claim, Issuers: []*refine.Issuer{model}})
		return err
	}
	claim := func(all string) []byte {
		return []byte(`{"resource":"payload","routes":[{"class":"Archive","all":` + all + `}]}`)
	}
	if err := check(log, claim(`["east"]`)); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name          string
		events, claim []byte
		want          string
	}{
		{"missing alternative", log, claim(`["east","west"]`), "declared binding misses"},
		{"spurious alternative", log, claim(`[]`), "Go issuer misses"},
		{"grant issued but never delivered", bytes.Replace(log, []byte(`{"after": 1, "op": "deliver", "site": "east", "key": {"token": 7, "generation": 1}},`), nil, 1), nil, "returns refuse"},
		{"delivery to another generation", bytes.Replace(log, []byte(`"op": "deliver", "site": "east", "key": {"token": 7, "generation": 1}`), []byte(`"op": "deliver", "site": "east", "key": {"token": 7, "generation": 2}`), 1), nil, "requires a grant"},
		{"west already delivered", bytes.Replace(log, []byte(`{"after": 3, "op": "learn"`), []byte(`{"after": 1, "op": "deliver", "site": "west", "key": {"token":7,"generation":1}}, {"after": 3, "op": "learn"`), 1), nil, "returns refuse"},
		{"borrow hidden as marker", bytes.Replace(log, []byte(`"entry": "Archive"`), []byte(`"entry": "Mark"`), 1), nil, "exactly when it borrows"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if err := check(tc.events, tc.claim); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
	east := `east`
	west := `grants["west"][key]`
	for _, tc := range []struct {
		cond  string
		n     int
		sites string
	}{
		{"east && !east", 1, ""}, // the body refuses on this impossible test, so submission needs no grant
		{"!east || east", 0, ""},
		{"!east || !east", 1, "east"},
		{"!east && !" + west, 2, "east,west"},
		{"!east || !" + west, 1, "east+west"},
		{`!east && !grants["\xe6\x9d\xb1"][key] && !grants["\ufffd"][key]`, 3, "east,東,\uFFFD"},
	} {
		revised := strings.Replace(string(src), "!"+east+" || "+west, tc.cond, 1)
		m, err := refine.ReadIssuer(refine.Source{Path: "issuer.go", Data: []byte(revised)})
		if err != nil {
			t.Fatal(err)
		}
		rs := m.Entries[0].Routes
		var names []string
		for _, r := range rs {
			names = append(names, strings.Join(r, "+"))
		}
		if len(rs) != tc.n || strings.Join(names, ",") != tc.sites {
			t.Errorf("%s: %v", tc.cond, rs)
		}
	}
	for _, tc := range []struct{ old, new, want string }{
		{"func Archive(", "func _(", "blank identifier"},
		{`"east"`, `"\xff"`, "UTF-8"},
		{`grants["west"][key]`, `grants["west"][Key{Token:key.Token}]`, "this key"},
		{"return token, payload, err", "return token, []byte{0}, err", "return of its token, buffer and error"},
		{"return 0, nil, iox.ErrWouldBlock\n", "if !east { return 0, nil, iox.ErrWouldBlock }; other := []byte{1}; t,e := b.Submit(urex.WriteOp{FD:fd, Offset:offset, Buf:other}); return t,other,e\n", "both backings"},
		{"marker := []byte{0xa5}", "marker := []byte{payload[0]}", "unsupported backing"},
	} {
		revised := strings.Replace(string(src), tc.old, tc.new, 1)
		if _, err := refine.ReadIssuer(refine.Source{Path: "issuer.go", Data: []byte(revised)}); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: want %q, got %v", tc.new, tc.want, err)
		}
	}
}
