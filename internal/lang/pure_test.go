// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang_test

import (
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestPureWitness(t *testing.T) {
	input := `["koto/pure/1",["inst",["tabs",["rec",["arr","Unit",0],0,["app",["lam",0,"()"],1]]],["all",0]]]`
	cert, err := lang.SpecializationCertificate([]byte(input), 7, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"(.inst (.tabs (.recFun (.arr .unit (.var 0)) (.var 0) (.app (.lam (.var 0) .unit) (.var 1)))) (.all (.var 0)))",
		"def fuel : Nat := 7", "by decide +kernel", "checked_result program fuel admitted", "render ⟨#[91,34,107,",
	} {
		if !strings.Contains(cert, want) {
			t.Fatalf("missing %q in certificate", want)
		}
	}
	for _, input := range []string{
		`["koto/ir/1",0]`, `["koto/pure/1",0] []`, `["koto/pure/1",["tabs",0,0]]`,
		`["koto/pure/1",["lam","()",0]]`, `["koto/pure/1",["all",0]]`, `["koto/pure/1",-1]`,
		`["koto/pure/1",1.2]`, `["koto/pure/1",["rec","Unit",{},0]]`,
	} {
		if _, err := lang.SpecializationCertificate([]byte(input), 7, false); err == nil {
			t.Errorf("accepted malformed pure IR %s", input)
		}
	}
}

func TestRoleBindingsAndPrefix(t *testing.T) {
	input := []byte(`["koto/roles/1",["a","a","雪"],["app",2,0]]`)
	cert, err := lang.SpecializationCertificate(input, 0, true)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"import Proof.RoleImage", "def prefixOnly : Bool := true",
		"String.fromUTF8! ⟨#[97]⟩, String.fromUTF8! ⟨#[97]⟩, String.fromUTF8! ⟨#[233,155,170]⟩",
		"def program : Source := (.app (.var 2) (.var 0))", "checked accepted"} {
		if !strings.Contains(cert, want) {
			t.Fatalf("missing %q", want)
		}
	}
	for _, bad := range []string{`["koto/roles/1","name",0]`, `["koto/roles/1",[true],0]`,
		`["koto/roles/1",[],["app",0]]`, `["koto/pure/1",0]`} {
		if _, err := lang.SpecializationCertificate([]byte(bad), 0, true); err == nil {
			t.Errorf("accepted malformed prefix request %s", bad)
		}
	}
}

func TestCallbackNames(t *testing.T) {
	const valid = `["koto/roles/1",["\ufffd","�"],["app",1,["app",2,0]]]`
	body := []byte(valid)
	for _, bad := range []string{`\ud800`, `\uDFFF`, "\xff"} {
		input := []byte(strings.Replace(valid, `\ufffd`, bad, 1))
		if _, err := lang.UtilityTargetCertificate(input, 2, ""); err == nil {
			t.Errorf("accepted callback name %q", bad)
		}
		if _, err := lang.GrowthCertificate(body, input); err == nil {
			t.Errorf("accepted previous callback name %q", bad)
		}
	}
	routes := []byte(`["koto/routes/1",0,[[["\ud800","\ufffd"],[]]]]`)
	if _, err := lang.RouteCertificate(body, routes); err == nil || !strings.Contains(err.Error(), "surrogate") {
		t.Errorf("malformed route binding: %v", err)
	}
	if _, err := lang.RouteTransferCertificate(body, routes, []byte(`["koto/routes/1",0,[[null,[]]]]`)); err == nil || !strings.Contains(err.Error(), "surrogate") {
		t.Errorf("malformed previous route binding: %v", err)
	}
}
