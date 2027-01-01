// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen_test

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
)

func TestOwnerMovesEraseInNativeCode(t *testing.T) {
	const prefix = "resource buffer held; resource fd session; session none; "
	plain := program(t, prefix+"release session; release held; return ();")
	moved := endpoint(t, prefix+"let first = held; let spare = (session); release spare; let last = first; release last; return ();")
	b := gogen.Binding{Package: "host", Machine: "Machine", Host: "Host",
		Methods: map[string]string{"release.held": "Free", "release.session": "Close"}}
	want, err := gogen.GenerateDirect(plain, b)
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := moved.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	direct, ok := moved.Direct(tree)
	if !ok {
		t.Fatal("lost straight-line source")
	}
	got, err := gogen.GenerateDirect(direct, b)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("moved and direct Go differ: %v\n%s", err, got)
	}
	graph, err := gogen.RecognizeDirectGraph(got, direct, b)
	if err != nil || !lang.SameGraph(graph, tree.Compact()) {
		t.Fatalf("recovered host operands: %v, %+v", err, graph)
	}
}

func TestConstantOwnershipPermutationErasesInNativeCode(t *testing.T) {
	const inventory = "resource buffer a; resource buffer b; session none; "
	plain := program(t, inventory+"release b; release a; return ();")
	swapped := endpoint(t, inventory+"let (x: buffer, y: buffer) = if false { (a,b) } else { (b,a) }; release x; release y; return ();")
	binding := gogen.Binding{Package: "host", Machine: "Machine", Host: "Host",
		Methods: map[string]string{"release.a": "FreeA", "release.b": "FreeB"}}
	want, err := gogen.GenerateDirect(plain, binding)
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := swapped.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	if got := swapped.RequiredBindings(swapped.Graph(tree)); !slices.Equal(got, []string{"release.b", "release.a"}) {
		t.Fatalf("expected the two physical releases in execution order, got %v", got)
	}
	direct, ok := swapped.Direct(tree)
	if !ok {
		t.Fatal("lost straight-line source")
	}
	got, err := gogen.GenerateDirect(direct, binding)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("constant swap must call FreeB then FreeA: %v\n%s", err, got)
	}
}

func endpoint(t *testing.T, source string) lang.Endpoint {
	t.Helper()
	p, err := lang.ReadEndpoint("test.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func program(t *testing.T, source string) lang.Program {
	t.Helper()
	e := endpoint(t, source)
	if _, _, err := e.Check(); err != nil {
		t.Fatal(err)
	}
	return e.Program
}

func binding(t *testing.T, p lang.Program) gogen.Binding {
	t.Helper()
	b := gogen.Binding{Package: "host", Machine: "Machine", Host: "Host", Methods: map[string]string{}}
	names := map[string]string{"send.bool": "SendBool", "send.unit": "SendUnit", "recv.bool": "ReceiveBool", "recv.unit": "ReceiveUnit", "close": "Close", "release.x": "Release"}
	for _, a := range p.Actions {
		b.Methods[p.BindingKey(a)] = names[p.BindingKey(a)]
	}
	data, err := json.Marshal(b)
	if err != nil {
		t.Fatal(err)
	}
	b, err = gogen.ReadBinding(strings.NewReader(string(data)), p, nil)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func TestTargetRecognition(t *testing.T) {
	for _, source := range []string{
		"session none; return ();",
		"session !Unit.?Bool.end; send (); recv Bool; close; return ();",
		"resource buffer x; session !Bool.?Unit.end; send false; recv Unit; close; release x; return true;",
	} {
		p := program(t, source)
		b := binding(t, p)
		code, err := gogen.GenerateDirect(p, b)
		if err != nil {
			t.Fatal(err)
		}
		actions, err := gogen.RecognizeDirect(code, p, b)
		if err != nil {
			t.Fatal(err)
		}
		if len(actions) != len(p.Actions) {
			t.Fatal("action count")
		}
		for i, got := range actions {
			want := p.Actions[i]
			want.Position = got.Position
			if !reflect.DeepEqual(got, want) {
				t.Fatalf("action %d: %+v != %+v", i, got, want)
			}
		}
	}
}

func TestTargetMutationRejection(t *testing.T) {
	p := program(t, "session !Bool.?Bool.end; send true; recv Bool; close; return true;")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	for _, change := range [][2]string{
		{"s.position = 1", "s.position = 2"},
		{"err != nil", "err == nil"},
		{"return progress, false, false, err", "return 0, false, false, err"},
		{"return progress, false, false, nil", "return progress, true, true, nil"},
		{"host.SendBool(true)", "host.SendBool(true, false)"},
		{"host.SendBool(true)", "other.SendBool(true)"},
		{"_, progress, err :=", "value, progress, err :="},
		{"position uint32", "position uint64"},
		{"case 0:", "default:"},
		{"return 0, true, true, nil", "return 0, false, true, nil"},
		{"switch s.position", "switch s.position + 1"},
	} {
		modified := strings.Replace(string(code), change[0], change[1], 1)
		if modified == string(code) {
			t.Fatalf("mutation did not apply: %v", change)
		}
		if _, err := gogen.RecognizeDirect([]byte(modified), p, b); err == nil {
			t.Fatalf("accepted mutation %v", change)
		}
	}
	// A changed payload is recovered as such, then rejected by the Lean image proof.
	modified := strings.Replace(string(code), "SendBool(true)", "SendBool(false)", 1)
	actions, err := gogen.RecognizeDirect([]byte(modified), p, b)
	if err != nil || actions[0].Value.Bool {
		t.Fatalf("did not recover actual payload: %v", err)
	}
}

func TestBindingRejection(t *testing.T) {
	p := program(t, "session end; close; return ();")
	for _, text := range []string{
		`{}`, `{"package":"host","machine":"Machine","host":"Host","methods":{}}`,
		`{"package":"_","machine":"Machine","host":"Host","methods":{"close":"Close"}}`,
		`{"package":"func","machine":"Machine","host":"Host","methods":{"close":"Close"}}`,
		`{"package":"host","machine":"bool","host":"Host","methods":{"close":"Close"}}`,
		`{"package":"host","machine":"Machine","host":"Host","methods":{"close":"Close"},"extra":true}`,
		`{"package":"host","machine":"Machine","host":"Host","methods":{"close":"Close"}} {}`,
		`{"package":"host","machine":"Machine","host":"Host","methods":{"send.bool":"Close"}}`,
	} {
		if _, err := gogen.ReadBinding(strings.NewReader(text), p, nil); err == nil {
			t.Fatalf("accepted %s", text)
		}
	}
	p = program(t, "session !Unit.end; send (); close; return ();")
	if _, err := gogen.ReadBinding(strings.NewReader(`{"package":"host","machine":"Machine","host":"Host","methods":{"send.unit":"Same","close":"Same"}}`), p, nil); err == nil {
		t.Fatal("accepted alias")
	}
}

func TestBindingFieldIdentity(t *testing.T) {
	p := program(t, "session ?Bool.end; recv Bool; close; return ();")
	const prefix = `{"package":"room","host":"Host","machine":"Player",`
	if _, err := gogen.ReadBinding(strings.NewReader(prefix+`"Methods":{"recv.bool":"Actual","close":"Close"}}`), p, nil); err != nil {
		t.Fatalf("one spelling of methods: %v", err)
	}
	for _, tc := range []struct{ fields, path string }{
		{`"methods":{"recv.bool":"Actual","recv.\u0062ool":"Default","close":"Close"}`, "/methods/recv.bool"},
		{`"methods":{"close":"Close"},"methods":{"recv.bool":"Default"}`, "/methods"},
		{`"methods":{"close":"Close"},"Methods":{"recv.bool":"Default"}`, "/Methods"},
	} {
		_, err := gogen.ReadBinding(strings.NewReader(prefix+tc.fields+"}"), p, nil)
		if err == nil || !strings.Contains(err.Error(), "duplicate field") || !strings.Contains(err.Error(), tc.path) {
			t.Errorf("expected duplicate at %s, got %v", tc.path, err)
		}
	}
	// A different case names a different action.
	_, err := gogen.ReadBinding(strings.NewReader(prefix+`"methods":{"recv.bool":"Actual","recv.Bool":"Other","close":"Close"}}`), p, nil)
	if err == nil || !strings.Contains(err.Error(), `unexpected binding "recv.Bool"`) {
		t.Errorf("expected a distinct action, got %v", err)
	}
}

func TestBindingRequirements(t *testing.T) {
	// The same keys require different methods for a protocol whose ordinal
	// type happens to be named bool. Report all missing and surplus keys.
	const binding = `{"package":"host","machine":"Echo","host":"Host","methods":{"close":"Close","recv.Bool":"Read","send.Bool":"Write"}}`
	p := program(t, "session ?Bool.!Bool.end; recv Bool; send true; close; return ();")
	_, err := gogen.ReadBinding(strings.NewReader(binding), p, nil)
	check := func(err error, payload string) {
		t.Helper()
		want := `missing method for "recv.bool" (want func() (` + payload + `, uint64, error))
missing method for "send.bool" (want func(` + payload + `) (uint64, error))
unexpected binding "recv.Bool"
unexpected binding "send.Bool"`
		if err == nil || err.Error() != want {
			t.Fatalf("want %s, got %v", want, err)
		}
	}
	check(err, "bool")
	port, err := lang.ReadProtocol("echo.koto", []byte("protocol Echo { type bool = Off | On; recv bool as x; send x; close; return x; }"))
	if err != nil {
		t.Fatal(err)
	}
	_, err = gogen.ReadPortBinding(strings.NewReader(binding), port)
	check(err, "uint32")
}

func TestActualHostTyping(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p := program(t, "session !Bool.end; send true; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	good := "package host\nimport \"errors\"\ntype Host struct{}\nfunc (*Host) SendBool(bool) (uint64,error) { return 0, errors.New(\"pending\") }; func (*Host) Close() (uint64,error) { return 0,nil }\n"
	cases := []struct {
		name, source string
		pass         bool
	}{
		{"concrete", good, true},
		{"wrong progress", strings.Replace(good, "(uint64,error)", "(uint32,error)", 1), false},
		{"variadic", strings.Replace(good, "SendBool(bool)", "SendBool(...bool)", 1), false},
		{"bad body", strings.Replace(good, "return 0,nil", "return missing,nil", 1), false},
		{"shadowed true", good + "var true = false\n", false},
		{"shadowed nil", good + "var nil error\n", false},
		{"interface", "package host; type Host interface{SendBool(bool)(uint64,error); Close()(uint64,error)}", false},
		{"promoted", strings.ReplaceAll(strings.Replace(good, "type Host struct{}", "type Host struct{Inner}; type Inner struct{}", 1), "(*Host)", "(*Inner)"), false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, data := range map[string]string{"go.mod": "module test.local/host\ngo 1.27\n", "host.go": tc.source} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
			defer cancel()
			evidence, err := gogen.CheckHost(ctx, dir, filepath.Join(dir, "machine.go"), code, b)
			if (err == nil) != tc.pass {
				t.Fatalf("pass=%t, got %v", tc.pass, err)
			}
			if tc.pass {
				if len(evidence.Sources["host.go"]) != 64 || evidence.GOOS == "" || evidence.GOARCH == "" {
					t.Fatal("missing host input identity")
				}
				if _, err := gogen.CheckHost(ctx, dir, filepath.Join(dir, "_ignored.go"), code, b); err == nil {
					t.Fatal("accepted ignored output filename")
				}
			}
		})
	}
}

func TestAllHostActionForms(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	host := `package host
type Host struct{}
func (*Host) SendBool(bool) (uint64,error) { return 0,nil }
func (*Host) SendUnit() (uint64,error) { return 0,nil }
func (*Host) ReceiveBool() (bool,uint64,error) { return true,0,nil }
func (*Host) ReceiveUnit() (uint64,error) { return 0,nil }
func (*Host) Close() (uint64,error) { return 0,nil }
func (*Host) Release() (uint64,error) { return 0,nil }
`
	for name, data := range map[string]string{"go.mod": "module test.local/forms\ngo 1.27\n", "host.go": host} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, source := range []string{
		"resource buffer x; session !Bool.!Unit.?Bool.?Unit.end; send false; send (); recv Bool; recv Unit; close; release x; return ();",
		"session none; return ();",
		"session end; return false;",
	} {
		p := program(t, source)
		b := binding(t, p)
		code, err := gogen.GenerateDirect(p, b)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := gogen.CheckHost(t.Context(), dir, filepath.Join(dir, "machine.go"), code, b); err != nil {
			t.Fatal(err)
		}
	}
}
