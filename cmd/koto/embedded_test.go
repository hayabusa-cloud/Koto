// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestGoBlockDiagnostics(t *testing.T) {
	bin := buildCLI(t)
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	write := func(name, data string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/room\n\ngo 1.27\n")
	write("host.json", `{"package":"room","machine":"Player","host":"Host","methods":{"close":"Close"}}`)
	const src = `session end;
close; return ();
go { type Host struct{}
  func (*Host)Close()(uint64,error){return missing,nil}
}`
	write("player.koto", src)
	e, err := lang.ReadEndpoint("player.koto", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	tree, _, err := e.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	write("player.kir", string(lang.EncodeImage(src, e.Graph(tree))))
	check := func(path string, want ...string) {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), bin, "compile", "-binding", "host.json", "-host", ".", "-o", "player.go", path)
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		if err == nil || bytes.Contains(out, []byte("koto-host-")) {
			t.Fatalf("compile %s: %v\n%s", path, err, out)
		}
		for _, message := range want {
			if !strings.Contains(string(out), message) {
				t.Fatalf("compile %s: want %q, got %v\n%s", path, message, err, out)
			}
		}
	}
	check("player.koto", "player.koto:4:44: undefined: missing")
	// A sibling temporary directory can produce ../ paths.
	t.Setenv("TMPDIR", t.TempDir())
	check("player.kir", "player.kir (embedded source):4:44: undefined: missing")
	// Go reports byte columns. Use Koto character columns on both sides
	// of the opening brace and on later lines in the same block.
	const local = "session end; /* 玩家 */ close; return (); go { type Host struct{}; var 名 = 未知\n" +
		"\tfunc (*Host) Close() (uint64, error) { return 名, missing }\n}"
	write("player.koto", local)
	write("player.kir", string(lang.EncodeImage(local, e.Graph(tree))))
	check("player.koto", "player.koto:1:74: undefined: 未知", "player.koto:2:51: undefined: missing")
	check("player.kir", "player.kir (embedded source):1:74: undefined: 未知", "player.kir (embedded source):2:51: undefined: missing")
	// Go can print a package-relative path when the overlay is inside it.
	tmp := filepath.Join(dir, "tmp at host")
	if err := os.Mkdir(tmp, 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("TMPDIR", tmp)
	// The field and the unbound name have the same spelling. Sorting imports
	// and simplifying the last expression must preserve the error location.
	write("player.koto", `session end;
close; return ();
go {import("strings";"fmt");type Host struct{missing int}
  func (*Host)Close()(uint64,error){return missing,nil};var n=((0XFF))
}`)
	check("player.koto", `player.koto:3:12: "strings"`, `player.koto:3:22: "fmt"`,
		"player.koto:4:44: undefined: missing")
	// The first two literals have the same spelling after formatting.
	const numbers = `session end;
close; return ();
go { type Host struct{}
  const a uint8 = 0X100
  const b uint8 = 0x100
  const c uint8 = 1E4
  const d uint8 = 00012i
  func (*Host) Close() (uint64, error) { return 0, nil }
}`
	write("player.koto", numbers)
	write("player.kir", string(lang.EncodeImage(numbers, e.Graph(tree))))
	check("player.koto", "player.koto:4:19:", "player.koto:5:19:", "player.koto:6:19:", "player.koto:7:19:")
	check("player.kir", "player.kir (embedded source):4:19:", "player.kir (embedded source):5:19:",
		"player.kir (embedded source):6:19:", "player.kir (embedded source):7:19:")
	// Sorting swaps the two aliases and the printer rewrites the paths.
	write("player.koto", `session end; close; return ();
go {
  import (
    shared "strings"
    shared "\x66mt"
    `+"`bytes`"+`
  )
  type Host struct{}
  func (*Host) Close() (uint64, error) { return 0, nil }
}`)
	check("player.koto", `player.koto:4:5: "strings" imported as shared`,
		`player.koto:5:5: "fmt" imported as shared`, `player.koto:6:5: "bytes" imported and not used`)
	// The loader can report an import on the dependency, using the logical
	// filename in a separate position field. The spec starts at the alias.
	const missing = `session end; close; return ();
go {
  import (
    "strings"
    myroom "example.org/room/missing"
  )
  type Host struct{}
  func (*Host) Close() (uint64, error) { return myroom.Close() }
}`
	write("player.koto", missing)
	check("player.koto", "player.koto:5:5:", "example.org/room/missing")
	directedImport := strings.Replace(missing, "  import", "//line edit.go:24\n  import", 1)
	write("player.kir", string(lang.EncodeImage(directedImport, e.Graph(tree))))
	check("player.kir", "player.kir (embedded source):6:5:", "example.org/room/missing")
	write("player.koto", strings.Replace(missing, "example.org/room/missing", "bad path", 1))
	check("player.koto", "player.koto:5:5: invalid import path")
	// Go reports the failing pattern in byte columns, including quoted paths.
	write("地 图.dat", "map")
	write("player.koto", `session end; close; return ();
go {
  import "embed"
  //go:embed "地 图.dat" "missing map.dat"
  var levels embed.FS
  type Host struct{}
  func (*Host) Close() (uint64, error) { return 0, nil }
}`)
	check("player.koto", "player.koto:4:24: pattern missing map.dat")
	write("player.koto", strings.NewReplacer("missing", "0", "Close", "Finish").Replace(src))
	check("player.koto", "generated player.go:", "close requires host.Close with signature func() (uint64, error)")
	// A Go line directive can omit the column and extend into the generated
	// machine. Both the authored token and the failed action need physical positions.
	const directed = `session end; close; return ();
go {
  type Host struct{}
  func (*Host) Close()(uint64,error){
//line play.go:222
    return missing,nil
  }
}`
	write("player.koto", directed)
	write("player.kir", string(lang.EncodeImage(directed, e.Graph(tree))))
	check("player.koto", "player.koto:6:12: undefined: missing")
	check("player.kir", "player.kir (embedded source):6:12: undefined: missing")
	write("player.koto", strings.NewReplacer("Close", "Finish", "missing", "0",
		"//line play.go:222", "/*line play.go:3:1*/").Replace(directed))
	check("player.koto", "generated player.go:", "close requires host.Close with signature func() (uint64, error)")
	// Go can refer back to an earlier token within the same diagnostic.
	write("player.koto", `session end;
close; return ();
go { type Host struct{}
  func (*Host)Close()(uint64,error){return 0,nil}
  func (*Host)Close()(uint64,error){return 1,nil}
  func first[T any]() {}
  func call(){first()}
}`)
	check("player.koto", "player.koto:5:15: method Host.Close already declared at player.koto:4:15",
		"cannot infer T (declared at player.koto:6:14)")
	// A real file in the package can have the same basename as the overlay.
	write("player.koto", strings.Replace(src, "missing", "0", 1))
	write("candidate.go", "package room\nvar choice = unknown\n")
	check("player.koto", "candidate.go:2:14: undefined: unknown")
	write("candidate.go", "package room\nimport _ \"example.org/room/missing\"\n")
	check("player.koto", "candidate.go:2:8:", "example.org/room/missing")
}

func TestRefreshRecordedHost(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	write := func(name, data string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	const source = "session end; close; return true;\ngo { type Host struct{}; func (*Host) Close() (uint64,error) { return 0,nil } }"
	write("go.mod", "module example.org/room\ngo 1.27\n")
	write("host.json", `{"package":"room","machine":"Referee","host":"Host","methods":{"close":"Close"}}`)
	write("referee.koto", source)
	const target = "referee_koto.go"
	run := func(want string, args ...string) {
		t.Helper()
		cmd := proofCommand(t, bin, args...)
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		if (err == nil) != (want == "") || !strings.Contains(string(out), want) {
			t.Fatalf("koto %v: want %q, got %v\n%s", args, want, err, out)
		}
	}
	// A portable pair has no host record and can be replaced by a host build.
	run("", "compile", "-portable", "referee.koto")
	run("", "compile", "referee.koto")
	saved := make(map[string]string)
	for _, path := range []string{target, target + ".proof.lean", target + ".json"} {
		data, err := os.ReadFile(filepath.Join(dir, path))
		if err != nil {
			t.Fatal(err)
		}
		saved[path] = string(data)
	}
	// The new source may differ. The old record identifies the old pair.
	write("referee.koto", strings.Replace(source, "true", "false", 1))
	for path, edit := range map[string]string{
		target:                 "package room\nconst Score = 42\n",
		target + ".proof.lean": "example : True := by trivial\n",
		target + ".json":       `{"players":4}`,
	} {
		write(path, edit)
		run("back up your edits and choose -o explicitly", "compile", "referee.koto")
		for name, want := range saved {
			if name == path {
				want = edit
			}
			if got, err := os.ReadFile(filepath.Join(dir, name)); err != nil || string(got) != want {
				t.Fatalf("changed %s after edit to %s: %v", name, path, err)
			}
		}
		write(path, saved[path])
	}
	// Switching modes cannot turn an incomplete host build into a portable pair.
	if err := os.Remove(filepath.Join(dir, target+".json")); err != nil {
		t.Fatal(err)
	}
	run(target+".json is missing", "compile", "referee.koto")
	run(target+".json is missing", "compile", "-portable", "referee.koto")
	// Restoring just the record must make the old pair eligible for refresh.
	write(target+".json", saved[target+".json"])
	run("", "compile", "referee.koto")
	run("", "check", "-target", target, "referee.koto")
	// Naming the destination explicitly permits replacement.
	write(target, saved[target])
	run("", "compile", "-o", target, "referee.koto")
	run("", "check", "-target", target, "referee.koto")
}

func TestEmbeddedHost(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	write := func(name, text string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	read := func(path string) []byte {
		t.Helper()
		b, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	run := func(args ...string) {
		t.Helper()
		if out, err := proofCommand(t, bin, args...).CombinedOutput(); err != nil {
			t.Fatalf("koto %v: %v\n%s", args, err, out)
		}
	}

	const source = `session ?Bool.end;
recv Bool as ready;
close;
return ready;

go {
  import "strings"
  type Host struct{ Command string }
  func (h *Host) Receive() (bool, uint64, error) {
    var host strings.Builder
    host.WriteString(h.Command)
    return host.String() == "ready", 1, nil
  }
  func (*Host) Close() (uint64, error) { return 0, nil }
}`
	write("go.mod", "module example.org/room\n\ngo 1.27\n")
	src := write("player.koto", source)
	binding := write("host.json", `{"package":"room","machine":"Player","host":"Host","methods":{"recv.bool":"Receive","close":"Close"}}`)
	// An embedded host adds a JSON record even without -host on the command line.
	const existing = `{"rounds":3}`
	record := write("player_koto.go.json", existing)
	if out, err := proofCommand(t, bin, "compile", src).CombinedOutput(); err == nil || !bytes.Contains(out, []byte("player_koto.go.json already exists without its target")) {
		t.Errorf("inferred output collision: %v\n%s", err, out)
	}
	if string(read(record)) != existing {
		t.Fatal("inferred output replaced the existing JSON file")
	}
	for _, name := range []string{"player_koto.go", "player_koto.go.proof.lean"} {
		if _, err := os.Stat(filepath.Join(dir, name)); !os.IsNotExist(err) {
			t.Fatalf("unexpected output %s: %v", name, err)
		}
	}
	ir, target := filepath.Join(dir, "player.kir"), filepath.Join(dir, "player.go")
	run("ir", "-o", ir, src)
	// The same source can supply a host-bound machine and a portable client.
	portable := filepath.Join(t.TempDir(), "client.go")
	run("compile", "-portable", "-o", portable, src)
	run("check", "-portable", "-target", portable, src)
	if bytes.Contains(read(portable), []byte("type Host struct")) {
		t.Fatal("portable target includes the embedded host")
	}
	if _, err := os.Stat(portable + ".json"); !os.IsNotExist(err) {
		t.Fatalf("unexpected host record for portable target: %v", err)
	}
	run("compile", "-binding", binding, "-host", dir, "-o", target, ir)
	check := []string{"check", "-binding", binding, "-host", dir, "-target", target, ir}
	run(check...)
	got := read(target)
	var report struct {
		Host struct {
			Block string `json:"go_block_sha256"`
		} `json:"host_typing"`
	}
	e, err := lang.ReadEndpoint(src, []byte(source))
	if err != nil || e.GoHost == nil || json.Unmarshal(read(target+".json"), &report) != nil ||
		report.Host.Block != verify.Digest([]byte(e.GoHost.Declarations)) || !bytes.Contains(got, []byte(e.GoHost.Declarations)) {
		t.Fatalf("missing authored declarations or evidence: %v\n%s", err, got)
	}
	write("player_test.go", `package room
import "testing"
func TestInput(t *testing.T) {
	for _, command := range []string{"ready", "waiting"} {
		h := &Host{command}
		var player Player
		if n, _, done, err := player.Step(h); n != 1 || done || err != nil { t.Fatal("receive", err) }
		if _, ready, done, err := player.Step(h); !done || ready != (command == "ready") || err != nil { t.Fatal("close", err) }
	}
}
`)
	test := exec.CommandContext(t.Context(), "go", "test", ".")
	test.Dir = dir
	if out, err := test.CombinedOutput(); err != nil {
		t.Fatalf("run generated endpoint: %v\n%s", err, out)
	}
	// A correctly typed edit to only the authored method must invalidate the file.
	write("player.go", string(bytes.Replace(got, []byte(`"ready"`), []byte(`"later"`), 1)))
	if out, err := proofCommand(t, bin, check...).CombinedOutput(); err == nil || !bytes.Contains(out, []byte("authored Go block")) {
		t.Fatalf("verify modified host: %v\n%s", err, out)
	}
	write("player.go", string(got))
	write("player.koto", string(bytes.Replace([]byte(source), []byte("bool, uint64"), []byte("bool, int"), 1)))
	out, err := proofCommand(t, bin, "check", "-json", src).CombinedOutput()
	var demand struct {
		Signatures map[string]string `json:"go_signatures"`
	}
	if err != nil || json.Unmarshal(out, &demand) != nil || !bytes.Contains(out, []byte("Go block parsed only")) ||
		demand.Signatures["recv.bool"] != "func() (bool, uint64, error)" || demand.Signatures["close"] != "func() (uint64, error)" {
		t.Fatalf("missing host check boundary: %v\n%s", err, out)
	}
	out, err = proofCommand(t, bin, "compile", "-binding", binding, "-host", dir, "-o", target, src).CombinedOutput()
	// One wrong progress type causes errors at several returns in Step.
	hint := "recv.bool requires host.Receive with signature " + demand.Signatures["recv.bool"]
	if err == nil || !bytes.Contains(out, []byte("host build")) || bytes.Count(out, []byte(hint)) != 1 || bytes.Contains(out, []byte("close requires")) {
		t.Fatalf("compile ill-typed host: %v\n%s", err, out)
	}
	if !bytes.Equal(read(target), got) {
		t.Fatal("failed compile replaced the previous machine")
	}
}
