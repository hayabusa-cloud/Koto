// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine_test

import (
	"bytes"
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/refine"
)

func issuerSource(t testing.TB, guard string) refine.Source {
	t.Helper()
	src, err := os.ReadFile("../../examples/execution/testdata/issuer.go")
	if err != nil {
		t.Fatal(err)
	}
	data := bytes.Replace(src, []byte(`if !east || grants["west"][key]`), []byte(guard), 1)
	return refine.Source{Path: "issuer.go", Data: data}
}

func TestReadIssuerOverlappingGuards(t *testing.T) {
	// A borrower needs East and must lack West. Neither the South nor
	// the North branch can then satisfy its second test.
	guard := `first := east && !grants["west"][key]
	second := (grants["south"][key] && !grants["\x65ast"][key]) ||
		(grants["north"][key] && grants["west"][key])
	if !first || !second`
	issuer, err := refine.ReadIssuer(issuerSource(t, guard))
	if err != nil {
		t.Fatal(err)
	}
	entry := issuer.Entries[0]
	if len(entry.Routes) != 0 {
		t.Fatalf("impossible borrowing routes: %v", entry.Routes)
	}
	var reads []string
	got := entry.Eval(func(site string) bool {
		reads = append(reads, site)
		return site != "west"
	})
	if got != "refuse" || !slices.Equal(reads, []string{"east", "west", "south", "north"}) {
		t.Fatalf("got %s after reading %v", got, reads)
	}
}

// The two forms must yield the same ordered route. Naming each half of
// the condition exercises guard substitution with disjoint continuations.
func BenchmarkReadIssuer(b *testing.B) {
	for _, n := range []int{32, 256, 1024} {
		var left, right strings.Builder
		left.WriteString("east")
		right.WriteString(`grants["west"][key]`)
		for i := 1; i < n; i++ {
			fmt.Fprintf(&left, ` && grants["east%d"][key]`, i)
			fmt.Fprintf(&right, ` && grants["west%d"][key]`, i)
		}
		for _, tc := range []struct{ name, guard string }{
			{"inline", fmt.Sprintf("if !(%s) || !(%s)", &left, &right)},
			{"aliases", fmt.Sprintf("first := %s\nsecond := %s\nif !first || !second", &left, &right)},
		} {
			b.Run(fmt.Sprintf("%s/%d", tc.name, n), func(b *testing.B) {
				source := issuerSource(b, tc.guard)
				b.ReportAllocs()
				for b.Loop() {
					issuer, err := refine.ReadIssuer(source)
					if err != nil {
						b.Fatal(err)
					}
					if routes := issuer.Entries[0].Routes; len(routes) != 1 || len(routes[0]) != 2*n {
						b.Fatalf("expected one route through %d sites", 2*n)
					}
				}
			})
		}
	}
}
