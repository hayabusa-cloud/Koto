// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine_test

import (
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/refine"
)

func TestExclusionSourceCoverage(t *testing.T) {
	body, err := os.ReadFile("../../examples/execution/testdata/issuer.go")
	if err != nil {
		t.Fatal(err)
	}
	inputs := []refine.Source{{Path: "issuer.go", Data: body}}
	const valid = `{"resource":"payload","entries":{"Archive":[1,0,1],"Mark":[0,2]}}`
	for _, layout := range []string{
		strings.Replace(valid, `"Mark"`, `"Other"`, 1), strings.Replace(valid, `"resource":"payload"`, `"resource":"ballot"`, 1),
		strings.Replace(valid, `"entries"`, `"Entries"`, 1),
		strings.Replace(valid, `"Mark":[0,2]`, `"Mark":[0],"\u004dark":[2]`, 1),
		strings.Replace(valid, `"Mark":[0,2]`, `"Mark":[0,2],"Other":[]`, 1),
		strings.Replace(valid, "[0,2]", "null", 1),
		strings.Replace(valid, "[0,2]", "[null]", 1),
		strings.Replace(valid, "[0,2]", "[-1]", 1),
		strings.Replace(valid, "[0,2]", "[18446744073709551616]", 1),
		valid + "{}",
	} {
		if _, err := refine.ExclusionCertificate([]byte(layout), inputs); err == nil {
			t.Errorf("accepted ambiguous or unbound layout %s", layout)
		}
	}
	proof, err := refine.ExclusionCertificate([]byte(valid), inputs)
	if err != nil || !strings.Contains(proof, "Exclusion.fromCode [issuer0] [0,1]") {
		t.Fatalf("range set in certificate: %v", err)
	}
}
