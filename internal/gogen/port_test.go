// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen_test

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
)

func TestChoiceErasure(t *testing.T) {
	source, err := os.ReadFile("../../examples/ports/exit.koto")
	if err != nil {
		t.Fatal(err)
	}
	emit := func(src []byte) []byte {
		t.Helper()
		p, err := lang.ReadProtocol("exit.koto", src)
		if err != nil {
			t.Fatal(err)
		}
		code, err := gogen.GeneratePort(p, gogen.Binding{
			Package: "ports", Machine: "Exit", Host: "Host",
			Methods: map[string]string{"recv.Bool": "Read", "send.Route": "Send", "close": "Close"},
		})
		if err != nil {
			t.Fatal(err)
		}
		return code
	}
	direct := []byte(`protocol Exit {
  type Route = East | North | West;
  recv Bool as eastClosed;
  let route = match(eastClosed, false: East, true: North);
  send route;
  close;
  return route;
}`)
	if !bytes.Equal(emit(source), emit(direct)) {
		t.Fatal("the choice and the direct match produced different Go machines")
	}
}

func TestForwardRank(t *testing.T) {
	// An identical rank coding at both ends can survive a type change.
	// Changing either the default or the discriminant changes the result.
	for _, tc := range []struct {
		expr string
		op   string
	}{
		{"match(x, Pass: Open, Claim(a): Won(a))", "input"},
		{"match(x, Pass: Won(Ada), Claim(a): Won(a))", "case"},
		{"match(x, Pass: Open, Claim(a): Won(Bo))", "case"},
	} {
		source := `protocol Bid {
  type Member = Ada | Bo;
  type Offer = Pass | Claim(Member);
  type Result = Open | Won(Member);
  recv Offer as x;
  close;
  return ` + tc.expr + `;
}`
		p, err := lang.ReadProtocol("bid.koto", []byte(source))
		if err != nil {
			t.Fatal(err)
		}
		b := gogen.Binding{Package: "room", Machine: "Bid", Host: "Host",
			Methods: map[string]string{"recv.Offer": "Read", "close": "Close"}}
		code, err := gogen.GeneratePort(p, b)
		if err != nil {
			t.Fatal(err)
		}
		read, err := gogen.RecognizePort(code, p, b)
		if err != nil {
			t.Fatal(err)
		}
		got, want := read[2], p.Code[2].Value
		if got.Op != tc.op {
			t.Errorf("%s: got %s, expected %s", tc.expr, got.Op, tc.op)
		}
		for v := range uint32(3) {
			if got.Eval([]uint32{v}) != want.Eval([]uint32{v}) {
				t.Errorf("%s: changed rank at %d", tc.expr, v)
			}
		}
	}
}

func TestPortPair(t *testing.T) {
	base := "../../examples/ports"
	read := func(name string) []byte {
		t.Helper()
		b, err := os.ReadFile(filepath.Join(base, name))
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	dir := t.TempDir()
	write := func(name string, b []byte) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), b, 0600); err != nil {
			t.Fatal(err)
		}
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	write("go.mod", []byte("module example.org/ports\n\ngo 1.27\n\nrequire code.hybscloud.com/koto v0.0.0\nreplace code.hybscloud.com/koto => "+root+"\n"))
	for _, file := range []string{"table.go", "table_test.go", "relay_host.go", "relay_test.go"} {
		write(file, read("testdata/"+file))
	}
	write("calls.json", read("calls.json"))
	for _, role := range []string{"player", "court", "relay"} {
		p, err := lang.ReadProtocol(role+".koto", read(role+".koto"))
		if err != nil {
			t.Fatal(err)
		}
		b, err := gogen.ReadPortBinding(bytes.NewReader(read(role+".json")), p)
		if err != nil {
			t.Fatal(err)
		}
		code, err := gogen.GeneratePort(p, b)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := gogen.RecognizePort(code, p, b); err != nil {
			t.Fatalf("recognize %s: %v", role, err)
		}
		name := role + ".go"
		if _, err := gogen.CheckPortHost(t.Context(), dir, filepath.Join(dir, name), code, b); err != nil {
			t.Fatal(err)
		}
		write(name, code)
	}
	cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", "-v", ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOWORK=off", "GOPROXY=off")
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, b)
	}
}
