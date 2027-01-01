// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen_test

import (
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
)

func TestGoUsesSuppliedLayout(t *testing.T) {
	const image = `["koto/ir/1","session ?Bool.end; recv Bool as x; close; return x;",
		[["branch",4,3],["return",false],["return",true],["close",1],["close",2]]]`
	e, err := lang.ReadEndpoint("role.kir", []byte(image))
	if err != nil {
		t.Fatal(err)
	}
	b, err := gogen.ReadBinding(strings.NewReader(`{"package":"host","machine":"Machine","host":"Host","methods":{"recv.bool":"Receive","close":"Close"}}`), e.Program, e.Image)
	if err != nil {
		t.Fatal(err)
	}
	code, err := gogen.GenerateGraph(e.Program, b, lang.Bool, e.Image)
	if err != nil {
		t.Fatal(err)
	}
	recovered, err := gogen.RecognizeGraph(code, e.Program, b, lang.Bool, len(e.Image))
	if err != nil || !lang.SameGraph(recovered, e.Image) {
		t.Fatalf("Go lost the imported addresses: %v", err)
	}
	// Both destinations start with a close and have the same Go result signature.
	edited := strings.Replace(string(code), "s.position = 4", "s.position = 3", 1)
	other, err := gogen.RecognizeGraph([]byte(edited), e.Program, b, lang.Bool, len(e.Image))
	if err != nil || lang.SameGraph(other, e.Image) {
		t.Fatalf("edited target was not distinguished: %v", err)
	}
}

func TestBranchGraphRecognition(t *testing.T) {
	e := endpoint(t, "session ?Bool.!Bool.end; recv Bool as x; send x; return x;")
	tree, out, err := e.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	want := tree.Compact()
	p := e.Program
	b, err := gogen.ReadBinding(strings.NewReader(`{"package":"host","machine":"Machine","host":"Host","methods":{"recv.bool":"ReceiveBool","send.bool":"SendBool"}}`), p, want)
	if err != nil {
		t.Fatal(err)
	}
	code, err := gogen.GenerateGraph(p, b, out.Type, want)
	if err != nil {
		t.Fatal(err)
	}
	graph, err := gogen.RecognizeGraph(code, p, b, out.Type, len(want))
	if err != nil || len(graph) != 5 || graph[0].Kind != "receive" || !graph[1].Action.Value.Bool || graph[3].Action.Value.Bool || !graph[2].Value.Bool || graph[4].Value.Bool {
		t.Fatalf("wrong actual graph: %v; %+v\n%s", err, graph, code)
	}
	for _, change := range [][2]string{
		{"err != nil", "err == nil"},
		{"if value", "if !value"},
		{"return progress, false, false, err", "return 0, false, false, err"},
		{"value, progress, err :=", "_, progress, err :="},
		{"s.position = 1", "s.position = 999"},
		{"host.SendBool(true)", "host.SendBool(true, false)"},
		{"return progress, true, true, nil", "return progress, false, true, nil"},
		{"return 0, false, true, nil", "return 0, true, true, nil"},
		{"case 0:", "default:"},
	} {
		modified := strings.Replace(string(code), change[0], change[1], 1)
		if modified == string(code) {
			t.Fatalf("mutation did not apply: %v", change)
		}
		if _, err := gogen.RecognizeGraph([]byte(modified), p, b, out.Type, len(want)); err == nil {
			t.Fatalf("accepted corrupted control: %v", change)
		}
	}
	// An in-range edge is recovered from the artifact; source correspondence
	// belongs to the independent Lean graph check, not this syntax recognizer.
	modified := strings.Replace(string(code), "s.position = 1", "s.position = 3", 1)
	wrong, err := gogen.RecognizeGraph([]byte(modified), p, b, out.Type, len(want))
	if err != nil || wrong[0].Next != 3 {
		t.Fatalf("actual changed edge was not recovered: %v", err)
	}
}

func TestBranchUnitAndImmediateReturn(t *testing.T) {
	for _, source := range []struct{ text, methods string }{
		{"session ?Unit.end; recv Unit as x; return x;", `"recv.unit":"ReceiveUnit"`},
		{"session ?Bool.end; recv Bool as x; return x;", `"recv.bool":"ReceiveBool"`},
		{"session ?Bool.end; recv Bool; if true { return (); } else { return (); }", `"recv.bool":"ReceiveBool"`},
		{"session none; if true { return true; } else { return false; }", ""},
	} {
		e := endpoint(t, source.text)
		tree, out, err := e.Elaborate()
		if err != nil {
			t.Fatal(err)
		}
		want := tree.Compact()
		p := e.Program
		b, err := gogen.ReadBinding(strings.NewReader(`{"package":"host","machine":"Machine","host":"Host","methods":{`+source.methods+`}}`), p, want)
		if err != nil {
			t.Fatal(err)
		}
		code, err := gogen.GenerateGraph(p, b, out.Type, want)
		if err != nil {
			t.Fatal(err)
		}
		if got, err := gogen.RecognizeGraph(code, p, b, out.Type, len(want)); err != nil || !lang.SameGraph(got, want) {
			t.Fatalf("%s: %v\n%s", source.text, err, code)
		}
	}
}
