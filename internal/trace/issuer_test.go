// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"bytes"
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/trace"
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
	endpoint := lang.Endpoint{Program: program(t, "resource buffer payload; session none; release payload; return ();")}
	check := func(events, claim []byte) error {
		_, err := trace.CheckIssuers(endpoint, events, claim, []*refine.Issuer{model})
		return err
	}
	if err := check(log, nil); err != nil {
		t.Fatal(err)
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
