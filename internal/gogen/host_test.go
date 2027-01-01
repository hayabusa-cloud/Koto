// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen_test

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/gogen"
)

func TestGenericHostMethodAtEndpointCalls(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p := program(t, "session !Bool.!Bool.end; send true; send false; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	const host = `package host
type Ballot bool
type Host struct{}
func (*Host) SendBool[T %s](value T) (uint64, error) { return 1, nil }
func (*Host) Close() (uint64, error) { return 0, nil }
func localVote(h *Host, ballot Ballot) { h.SendBool(ballot) }
`
	for _, tc := range []struct{ constraint, argument string }{
		{"~bool", "bool"},
		{"Ballot", "test.local/vote.Ballot"},
	} {
		t.Run(tc.constraint, func(t *testing.T) {
			dir := t.TempDir()
			for name, data := range map[string]string{
				"go.mod":     "module test.local/vote\ngo 1.27\n",
				"host.go":    fmt.Sprintf(host, tc.constraint),
				"machine.go": string(code),
			} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			// Both declarations accept the generated Boolean literals in Go.
			cmd := exec.CommandContext(t.Context(), "go", "build", ".")
			cmd.Dir = dir
			if output, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("Go build: %v\n%s", err, output)
			}
			evidence, err := gogen.CheckHost(t.Context(), dir, "machine.go", code, b)
			want := "func(value " + tc.argument + ") (uint64, error)"
			if tc.argument == "bool" {
				if err != nil || evidence.Methods["send.bool"] != want {
					t.Fatalf("send.bool signature = %q, want %q: %v", evidence.Methods["send.bool"], want, err)
				}
			} else if err == nil || !strings.Contains(err.Error(), "incompatible signature "+want+" for send.bool, want func(bool) (uint64, error)") {
				t.Fatalf("want rejection of %s for send.bool, got %v", want, err)
			}
		})
	}
}

func TestHostBuildCorrespondence(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	const host = "package host\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) { return 0,nil }\n"
	for _, tc := range []struct {
		name, version, source, stale string
		pass                         bool
	}{
		{"module language version", "1.21", host + "func newer() { for range 1 {} }\n", "", false},
		{"file language version", "1.21", "//go:build go1.22\n\n" + host + "func newer() { for range 1 {} }\n", "", true},
		{"missing embedded file", "1.27", "package host\nimport _ \"embed\"\n//go:embed absent.txt\nvar asset string\n" + strings.TrimPrefix(host, "package host\n"), "", false},
		{"embedded generated report", "1.27", "package host\nimport _ \"embed\"\n//go:embed a_machine.go.json\nvar asset string\n" + strings.TrimPrefix(host, "package host\n"), "", true},
		{"multiple generated files in one string", "1.27", "package host\nimport _ \"embed\"\n//go:embed a_machine.go.*\nvar asset string\n" + strings.TrimPrefix(host, "package host\n"), "", false},
		{"replace stale package", "1.27", host, "package stale\n", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, data := range map[string]string{
				"go.mod":  "module test.local/host\ngo " + tc.version + "\n",
				"host.go": tc.source,
			} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			target := filepath.Join(dir, "a_machine.go")
			if tc.stale != "" {
				if err := os.WriteFile(target, []byte(tc.stale), 0600); err != nil {
					t.Fatal(err)
				}
			}
			_, checkErr := gogen.CheckHost(t.Context(), dir, target, code, b)
			if (checkErr == nil) != tc.pass {
				t.Errorf("CheckHost accepted=%t, want %t: %v", checkErr == nil, tc.pass, checkErr)
			}
			before, err := os.ReadFile(target)
			if tc.stale == "" {
				if !os.IsNotExist(err) {
					t.Fatalf("validation created output: %v", err)
				}
			} else if err != nil || string(before) != tc.stale {
				t.Fatalf("validation changed existing output: %v", err)
			}
			// Independently ask the Go toolchain about the prospective package.
			for file, data := range map[string][]byte{target: code, target + ".json": []byte("{}\n"), target + ".proof.lean": []byte("-- proof\n")} {
				if err := os.WriteFile(file, data, 0600); err != nil {
					t.Fatal(err)
				}
			}
			cmd := exec.CommandContext(t.Context(), "go", "build", "-mod=readonly", ".")
			cmd.Dir = dir
			if output, err := cmd.CombinedOutput(); (err == nil) != tc.pass {
				t.Fatalf("Go build accepted=%t, want %t: %v\n%s", err == nil, tc.pass, err, output)
			}
		})
	}
}

func TestHostEmbeddedAssets(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOTMPDIR", t.TempDir())
	dir := t.TempDir()
	const asset = "assets/koto-host-saved/rules.txt"
	const data = "world"
	if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, asset)), 0700); err != nil {
		t.Fatal(err)
	}
	assets := filepath.Join(dir, "assets")
	t.Setenv("TMPDIR", assets)
	for name, contents := range map[string]string{
		"go.mod": "module test.local/host\ngo 1.27\n",
		asset:    data,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	const host = `package host
import %s
//go:embed %s
var rules %s
type Host struct{}
func (*Host) Close() (uint64, error) { return 0, nil }
`
	check := func(t *testing.T, imp, pattern, typ string) {
		t.Helper()
		src := fmt.Sprintf(host, imp, pattern, typ)
		if err := os.WriteFile(filepath.Join(dir, "host.go"), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		got, err := gogen.CheckHost(t.Context(), dir, "machine.go", code, b)
		if err != nil {
			t.Fatal(err)
		}
		if len(got.Embedded) != 1 || got.Embedded[asset] != fmt.Sprintf("%x", sha256.Sum256([]byte(data))) {
			t.Fatalf("embedded %v, want only %s with its original digest", got.Embedded, asset)
		}
	}
	t.Run("glob", func(t *testing.T) {
		check(t, `"embed"`, "assets/*", "embed.FS")
	})
	t.Run("single file", func(t *testing.T) {
		check(t, `_ "embed"`, "all:assets", "string")
	})
	t.Run("module cache", func(t *testing.T) {
		t.Setenv("GOMODCACHE", assets)
		check(t, `_ "embed"`, "all:assets", "string")
	})
}

func TestHostThroughSymlink(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	alias := filepath.Join(t.TempDir(), "room")
	if err := os.Symlink(dir, alias); err != nil {
		t.Skipf("symlinks unavailable: %v", err)
	}
	t.Chdir(alias)
	write := func(name, data string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module test.local/room\ngo 1.27\n")
	write("lobby.txt", "lobby")
	write("arena.txt", "arena")
	p := program(t, `session end; close; return ();
go {
  import _ "embed"
  //go:embed arena.txt
  var scene string
  type Host struct{}
  func (*Host) Close() (uint64, error) { return 0, nil }
}`)
	b := binding(t, p)
	machine, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	code, err := b.WithHost(machine)
	if err != nil {
		t.Fatal(err)
	}
	check := func(stage string) {
		t.Helper()
		got, err := gogen.CheckHost(t.Context(), ".", "machine.go", code, b)
		if err != nil || len(got.Embedded) != 1 || got.Embedded["arena.txt"] == "" {
			t.Errorf("%s: want only arena.txt from the candidate, got %v, %v", stage, got.Embedded, err)
		}
	}
	check("first build")
	write("machine.go", strings.Replace(string(code), "arena.txt", "lobby.txt", 1))
	check("rebuild")
}

func TestHostConfiguredTarget(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "")
	t.Setenv("GOARCH", "")
	arch := "386"
	word := 4
	if runtime.GOARCH == arch {
		arch = "amd64"
		word = 8
	}
	dir := t.TempDir()
	for name, data := range map[string]string{
		"go.mod":  "module test.local/target\ngo 1.27\n",
		"host.go": fmt.Sprintf("package host\nimport \"unsafe\"\nvar _ [%d]byte = [unsafe.Sizeof(int(0))]byte{}\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) { return 0,nil }\n", word),
		"goenv":   "GOOS=linux\nGOARCH=" + arch + "\nCGO_ENABLED=0\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("GOENV", filepath.Join(dir, "goenv"))
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	target := filepath.Join(dir, "machine_"+arch+".go")
	evidence, err := gogen.CheckHost(t.Context(), dir, target, code, b)
	if err != nil {
		t.Fatal(err)
	}
	if evidence.GOOS != "linux" || evidence.GOARCH != arch {
		t.Fatalf("wrong target evidence: %+v", evidence)
	}
	if _, err := gogen.CheckHost(t.Context(), dir, filepath.Join(dir, "machine_"+runtime.GOARCH+".go"), code, b); err == nil {
		t.Fatal("accepted output excluded by the configured target")
	}
}

func TestHostBuildInputs(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	write := func(name, data string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	const host = "package host\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) {return 1,nil}\n"
	write("go.mod", "module test.local/room\ngo 1.27\n")
	write("host.txt", host)
	write("other.txt", strings.Replace(host, "return 1", "return 2", 1))
	write("overlay.json", `{"Replace":{"host.go":"other.txt"}}`)
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	target := filepath.Join(dir, "machine.go")
	t.Run("overlay path and table entries", func(t *testing.T) {
		if err := os.MkdirAll(filepath.Join(dir, "chosen", "shared"), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink("chosen/shared", filepath.Join(dir, "link")); err != nil {
			t.Skipf("symlinks unavailable: %v", err)
		}
		// Go follows link/.. when opening the manifest, but cleans the table entries.
		file := filepath.Join(dir, "chosen", "overlay.json")
		if err := os.WriteFile(file, []byte(`{"Replace":{"host.go":"link/../host.txt"}}`), 0600); err != nil {
			t.Fatal(err)
		}
		for _, path := range []string{"link/../overlay.json", dir + "/link/../overlay.json"} {
			t.Setenv("GOFLAGS", "-overlay="+path)
			got, err := gogen.CheckHost(t.Context(), dir, target, code, b)
			if err != nil || got.Sources["host.go"] != fmt.Sprintf("%x", sha256.Sum256([]byte(host))) {
				t.Fatalf("wrong host through %s: %v, %v", path, got.Sources, err)
			}
		}
	})
	write("machine.go", "//go:build ignore\n\npackage main\n")
	write("machine.go.proof.lean", host)
	write("machine.go.json", `{"Replace":{"host.go":"host.txt"}}`)
	write("source.json", `{"Replace":{"host.go":"machine.go.proof.lean"}}`)
	write("ignored.json", `{"Replace":{"host.go":"host.txt","extra.go":"machine.go"}}`)
	write("platform.json", `{"Replace":{"host.go":"host.txt","extra_windows.go":"missing.txt"}}`)
	t.Run("inactive platform", func(t *testing.T) {
		t.Setenv("GOOS", "linux")
		t.Setenv("GOFLAGS", "-overlay=platform.json")
		if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err != nil {
			t.Fatalf("Go excludes extra_windows.go by name: %v", err)
		}
	})
	for _, tc := range []struct{ overlay, conflict string }{
		{"machine.go.json", "machine.go.json"},
		{"source.json", "machine.go.proof.lean"},
		{"ignored.json", "extra.go"},
	} {
		t.Run(tc.overlay, func(t *testing.T) {
			t.Setenv("GOFLAGS", "-overlay="+tc.overlay)
			if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err == nil || !strings.Contains(err.Error(), tc.conflict) {
				t.Fatalf("expected conflict with %s, got %v", tc.conflict, err)
			}
		})
	}
	for _, pkg := range []string{"host", "host_test"} {
		t.Run("test source in "+pkg, func(t *testing.T) {
			// The overlay makes the proposed proof destination a Go test source.
			write("room.go.proof.lean", "package "+pkg+"\nconst rounds = 3\n")
			write("tests.json", `{"Replace":{"host.go":"host.txt","room_test.go":"room.go.proof.lean"}}`)
			t.Setenv("GOFLAGS", "-overlay=tests.json")
			got, err := gogen.CheckHost(t.Context(), dir, target, code, b)
			if err != nil || len(got.Sources) != 1 || got.Sources["host.go"] == "" {
				t.Fatalf("test source changed the production inputs: %v, %v", got.Sources, err)
			}
			if _, err := gogen.CheckHost(t.Context(), dir, filepath.Join(dir, "room.go"), code, b); err == nil ||
				!strings.Contains(err.Error(), "room_test.go") || !strings.Contains(err.Error(), "room.go.proof.lean") {
				t.Fatalf("expected a conflict with the test source, got %v", err)
			}
		})
	}
	t.Run("links to the report", func(t *testing.T) {
		if err := os.Symlink("machine.go.json", filepath.Join(dir, "symbolic.json")); err != nil {
			t.Skipf("symlinks unavailable: %v", err)
		}
		t.Setenv("GOFLAGS", "-overlay=symbolic.json")
		if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err == nil || !strings.Contains(err.Error(), "symbolic.json") {
			t.Fatalf("overlay reads through the report: %v", err)
		}
		if err := os.Link(target+".json", filepath.Join(dir, "separate.json")); err != nil {
			t.Skipf("hard links unavailable: %v", err)
		}
		t.Setenv("GOFLAGS", "-overlay=separate.json")
		if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err != nil {
			t.Fatalf("publishing the report leaves a separate hard link intact: %v", err)
		}
	})
	t.Run("embedded links", func(t *testing.T) {
		t.Setenv("GODEBUG", "embedfollowsymlinks=1")
		write("host.go", strings.Replace(host, "package host\n", "package host\nimport \"embed\"\n//go:embed *-report.json\nvar reports embed.FS\n", 1))
		if err := os.Symlink("machine.go.json", filepath.Join(dir, "current-report.json")); err != nil {
			t.Skipf("symlinks unavailable: %v", err)
		}
		if err := os.Link(target+".json", filepath.Join(dir, "old-report.json")); err != nil {
			t.Skipf("hard links unavailable: %v", err)
		}
		got, err := gogen.CheckHost(t.Context(), dir, target, code, b)
		if err != nil {
			t.Fatal(err)
		}
		if len(got.Embedded) != 1 || got.Embedded["old-report.json"] == "" || got.EmbeddedOutputs["current-report.json"] != "report" {
			t.Fatalf("embedded files %v, outputs %v", got.Embedded, got.EmbeddedOutputs)
		}
	})
}

func TestHostOverlayInDependency(t *testing.T) {
	t.Setenv("GOWORK", "off")
	closeOnly := replayBuild{"session end; close; return ();", true}
	send := replayBuild{"session !Bool.end; send true; close; return ();", false}
	t.Run("overlay", func(t *testing.T) {
		t.Setenv("GOFLAGS", "-overlay=overlay.json")
		dir := replayHost(t, "test.local/replay")
		if err := os.WriteFile(filepath.Join(dir, "overlay.json"), []byte(`{"Replace":{"../machine.go":"machine.go"}}`), 0600); err != nil {
			t.Fatal(err)
		}
		checkReplayBuild(t, dir, closeOnly, send, closeOnly)
	})
	t.Run("symlink", func(t *testing.T) {
		t.Setenv("GOFLAGS", "")
		dir := replayHost(t, "test.local/replay")
		if err := os.Symlink("room/machine.go", filepath.Join(filepath.Dir(dir), "machine.go")); err != nil {
			t.Skipf("symlinks unavailable: %v", err)
		}
		checkReplayBuild(t, dir, closeOnly, send, closeOnly)
	})
	t.Run("directory symlink", func(t *testing.T) {
		t.Setenv("GOFLAGS", "-overlay=overlay.json")
		dir := replayHost(t, "test.local/replay/mirror")
		if err := os.Symlink("room", filepath.Join(filepath.Dir(dir), "mirror")); err != nil {
			t.Skipf("symlinks unavailable: %v", err)
		}
		// Both packages see the same directory. Only host.go differs.
		overlay := filepath.Join(dir, "overlay.json")
		if err := os.WriteFile(overlay, []byte(`{"Replace":{"../mirror/host.go":"../host.go"}}`), 0600); err != nil {
			t.Fatal(err)
		}
		checkReplayBuild(t, dir, send, closeOnly, send)

		// A caller can explicitly exclude the shared machine from replay.
		if err := os.WriteFile(overlay, []byte(`{"Replace":{"../mirror/host.go":"../host.go","../mirror/machine.go":""}}`), 0600); err != nil {
			t.Fatal(err)
		}
		checkReplayBuild(t, dir, replayBuild{send.source, true})
	})
}

// The room and its replay dependency share one machine. Only the room's
// host can send a Boolean.
func replayHost(t *testing.T, dependency string) string {
	t.Helper()
	root := t.TempDir()
	dir := filepath.Join(root, "room")
	if err := os.Mkdir(dir, 0700); err != nil {
		t.Fatal(err)
	}
	const host = "type Host struct{}\nfunc (*Host) Close() (uint64,error) { return 0,nil }\n"
	for name, data := range map[string]string{
		"go.mod":       "module test.local/replay\ngo 1.27\n",
		"host.go":      "package host\n" + host,
		"room/host.go": fmt.Sprintf("package host\nimport _ %q\n", dependency) + host + "func (*Host) SendBool(bool) (uint64,error) { return 1,nil }\n",
	} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

type replayBuild struct {
	source string
	pass   bool
}

func checkReplayBuild(t *testing.T, dir string, builds ...replayBuild) {
	t.Helper()
	target := filepath.Join(dir, "machine.go")
	for _, tc := range builds {
		p := program(t, tc.source)
		b := binding(t, p)
		code, err := gogen.GenerateDirect(p, b)
		if err != nil {
			t.Fatal(err)
		}
		_, checkErr := gogen.CheckHost(t.Context(), dir, target, code, b)
		if err := os.WriteFile(target, code, 0600); err != nil {
			t.Fatal(err)
		}
		cmd := exec.CommandContext(t.Context(), "go", "build", ".")
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		if (checkErr == nil) != tc.pass || (err == nil) != tc.pass {
			t.Errorf("%s: want accepted=%t, CheckHost: %v, go build: %v\n%s", tc.source, tc.pass, checkErr, err, out)
		}
	}
}

func TestHostOverlayCorrespondence(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	if err := os.Mkdir(filepath.Join(dir, "tables"), 0700); err != nil {
		t.Fatal(err)
	}
	const host = "package host\nimport \"embed\"\n//go:embed tables/*.json\nvar tables embed.FS\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) { return 0,nil }\n"
	const table = "[null,6]"
	for name, data := range map[string]string{
		"go.mod":              "module test.local/overlay\ngo 1.27\n",
		"host.go":             "package host\nvar broken int = \"invalid\"\n",
		"host.txt":            host,
		"deleted.go":          "package obsolete\n",
		"tagged.go":           "//go:build koto_test\n\npackage host\nvar _ Host\n",
		"excluded.go":         "//go:build !koto_test\n\npackage host\nvar broken int = \"invalid\"\n",
		"tables/resume.json":  "[null,7]",
		"tables/deleted.json": "[]",
		"table.txt":           table,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	replacements := map[string]string{
		"host.go":             "host.txt",
		"deleted.go":          "",
		"tables/resume.json":  "table.txt",
		"tables/deleted.json": "",
		"tables/proof.json":   "machine.go.proof.lean",
		"tables/report.json":  "machine.go.json",
		"tables/machine.json": "machine.go",
	}
	overlay, err := json.Marshal(struct{ Replace map[string]string }{replacements})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "overlay with spaces.json"), overlay, 0600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOFLAGS", "-overlay=unused.json '-tags=koto_test' '--overlay=overlay with spaces.json'")
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.GenerateDirect(p, b)
	if err != nil {
		t.Fatal(err)
	}
	target := filepath.Join(dir, "machine.go")
	evidence, err := gogen.CheckHost(t.Context(), dir, target, code, b)
	if err != nil {
		t.Fatal(err)
	}
	if len(evidence.Sources) != 2 || evidence.Sources["tagged.go"] == "" || evidence.Sources["host.go"] != fmt.Sprintf("%x", sha256.Sum256([]byte(host))) {
		t.Fatalf("evidence does not identify the checked overlay: %+v", evidence.Sources)
	}
	if len(evidence.Embedded) != 1 || evidence.Embedded["tables/resume.json"] != fmt.Sprintf("%x", sha256.Sum256([]byte(table))) {
		t.Fatalf("embedded files differ from the Go overlay: %v", evidence.Embedded)
	}
	outputs := evidence.EmbeddedOutputs
	if len(outputs) != 3 || outputs["tables/proof.json"] != "certificate" || outputs["tables/report.json"] != "report" || outputs["tables/machine.json"] != "target" {
		t.Fatalf("lost embedded output aliases on first build: %v", outputs)
	}
	t.Run("symbolic overlay backing", func(t *testing.T) {
		if err := os.Symlink("machine.go.proof.lean", filepath.Join(dir, "proof-link")); err != nil {
			t.Skipf("symlinks unavailable: %v", err)
		}
		alias := filepath.Join(dir, "symlink-overlay.json")
		data := strings.Replace(string(overlay), `"machine.go.proof.lean"`, `"proof-link"`, 1)
		if err := os.WriteFile(alias, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		t.Setenv("GOFLAGS", "-tags=koto_test -overlay="+alias)
		got, err := gogen.CheckHost(t.Context(), dir, target, code, b)
		if err != nil || got.EmbeddedOutputs["tables/proof.json"] != "certificate" {
			t.Fatalf("symbolic overlay backing: %v, %v", got.EmbeddedOutputs, err)
		}
	})
	t.Run("report used as dependency source", func(t *testing.T) {
		// Both packages can compile the machine, but the report is data.
		if err := os.Mkdir(filepath.Join(dir, "lib"), 0700); err != nil {
			t.Fatal(err)
		}
		for name, data := range map[string]string{
			"lib/host.go":     "package host\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) { return 0,nil }\n",
			"import.txt":      "package host\nimport _ \"test.local/overlay/lib\"\n",
			"dependency.json": `{"Replace":{"host.go":"lib/host.go","import.go":"import.txt","deleted.go":"","lib/data.go":"machine.go.json"}}`,
		} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
				t.Fatal(err)
			}
		}
		t.Setenv("GOFLAGS", "-tags=koto_test -overlay=dependency.json")
		for _, state := range []string{"missing", "stale"} {
			if state == "stale" {
				if err := os.WriteFile(target+".json", []byte("package host\n"), 0600); err != nil {
					t.Fatal(err)
				}
			}
			if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err == nil || !strings.Contains(err.Error(), "test.local/overlay/lib") {
				t.Fatalf("%s report: expected a dependency source error, got %v", state, err)
			}
		}
	})
	for name, data := range map[string][]byte{target: code, target + ".proof.lean": []byte("-- proof\n"), target + ".json": []byte("{}\n")} {
		if err := os.WriteFile(name, data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.CommandContext(t.Context(), "go", "build", "-mod=readonly", ".")
	cmd.Dir = dir
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("overlaid Go build failed: %v\n%s", err, output)
	}
	// Publishing the target must affect the file that a later Go build sees.
	if err := os.WriteFile(filepath.Join(dir, "stale.txt"), []byte("package host\n"), 0600); err != nil {
		t.Fatal(err)
	}
	replacements["machine.go"] = "stale.txt"
	overlay, err = json.Marshal(struct{ Replace map[string]string }{replacements})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "overlay with spaces.json"), overlay, 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err == nil || !strings.Contains(err.Error(), "output") {
		t.Fatalf("accepted output hidden by caller overlay: %v", err)
	}
	delete(replacements, "machine.go")
	overlay, err = json.Marshal(struct{ Replace map[string]string }{replacements})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "overlay with spaces.json"), overlay, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "host.txt"), []byte("package host\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := gogen.CheckHost(t.Context(), dir, target, code, b); err == nil {
		t.Fatal("accepted an invalid overlaid host")
	}
}
