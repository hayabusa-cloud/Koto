// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"bytes"
	"os"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
)

func TestSharedDecision(t *testing.T) {
	const path = "../../examples/framed/testdata/award/table.koto"
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	p, err := lang.ReadProtocol(path, src)
	if err != nil {
		t.Fatal(err)
	}
	generate := func(p *lang.Protocol, peers []int) ([]byte, Binding) {
		t.Helper()
		plan, err := specialize(p, peers, 5)
		if err != nil {
			t.Fatal(err)
		}
		b := Binding{Package: "main", Machine: "machine", Host: "owner", native: plan.calls}
		code, err := GeneratePort(p, b)
		if err != nil {
			t.Fatal(err)
		}
		if _, _, err := nativeOperands(code, p, b); err != nil {
			t.Fatal(err)
		}
		return code, b
	}
	separate, _ := generate(p, []int{2, 1, 2, 1})
	if bytes.Contains(separate, []byte("int(s.position)")) {
		t.Fatal("descending lanes cannot use an increasing index")
	}
	// Checking a separate choice still requires its decision table, but
	// cannot change the sharing of the award across sends and return.
	withChoice := bytes.Replace(src, []byte("let result ="),
		[]byte("let ready = choose[false, false: true, true: false];\n  let result ="), 1)
	q, err := lang.ReadProtocol(path, withChoice)
	if err != nil {
		t.Fatal(err)
	}
	peers := []int{2, 3, 3, 2}
	src, b := generate(p, peers)
	if other, _ := generate(q, peers); !q.HasChoices() || !bytes.Equal(src, other) {
		t.Fatal("an unrelated choice changed the shared polling method")
	}
	_, calls, err := nativeOperands(src, p, b)
	if err != nil || calls != "[.read 2,.read 3,.borrow 3 0,.send 3 0,.send 2 1,.close,.release 0,.ret]" {
		t.Fatal(calls, err)
	}
	for _, change := range [][2]string{
		{"case 0, 1:", "case 1, 0:"},
		{"int(s.position) + 2", "int(s.position) * 2"},
		{"s.data[s.position] = input", "s.data[0] = input"},
		{"if input >= 3", "if input > 3"},
		{"if err == nil", "if err != nil"},
		{"s.position++", "s.position += 2"},
		{"if s.position == 7", "if s.position == 6"},
		{"return progress, v0, true", "return progress, 0, true"},
		{"v0 := s.data[0]", "v0 := s.data[99]"},
		{"v0 := s.data[0]", "v0 := s.data[0];host.end()"},
	} {
		alt := bytes.Replace(src, []byte(change[0]), []byte(change[1]), 1)
		if _, _, err := nativeOperands(alt, p, b); err == nil {
			t.Errorf("accepted %q", change[1])
		}
	}
}
