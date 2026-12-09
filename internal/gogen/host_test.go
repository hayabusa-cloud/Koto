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
	code, err := gogen.Generate(p, b)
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
			} else if err == nil || !strings.Contains(err.Error(), "incompatible signature "+want+" for send.bool") {
				t.Fatalf("want rejection of %s for send.bool, got %v", want, err)
			}
		})
	}
}

func TestHostBuildCorrespondence(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p := program(t, "session end; close; return ();")
	b := binding(t, p)
	code, err := gogen.Generate(p, b)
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
		{"missing embedded file", "1.26.0", "package host\nimport _ \"embed\"\n//go:embed absent.txt\nvar asset string\n" + strings.TrimPrefix(host, "package host\n"), "", false},
		{"embedded generated report", "1.26.0", "package host\nimport _ \"embed\"\n//go:embed a_machine.go.json\nvar asset string\n" + strings.TrimPrefix(host, "package host\n"), "", true},
		{"multiple generated files in one string", "1.26.0", "package host\nimport _ \"embed\"\n//go:embed a_machine.go.*\nvar asset string\n" + strings.TrimPrefix(host, "package host\n"), "", false},
		{"replace stale package", "1.26.0", host, "package stale\n", true},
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
		"go.mod":  "module test.local/target\ngo 1.26.0\n",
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
	code, err := gogen.Generate(p, b)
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

func TestHostOverlayCorrespondence(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	if err := os.Mkdir(filepath.Join(dir, "tables"), 0700); err != nil {
		t.Fatal(err)
	}
	const host = "package host\nimport \"embed\"\n//go:embed tables/*.json\nvar tables embed.FS\ntype Host struct{}\nfunc (*Host) Close() (uint64,error) { return 0,nil }\n"
	const table = "[null,6]"
	for name, data := range map[string]string{
		"go.mod":                "module test.local/overlay\ngo 1.26.0\n",
		"host.go":               "package host\nvar broken int = \"invalid\"\n",
		"host.txt":              host,
		"deleted.go":            "package obsolete\n",
		"tagged.go":             "//go:build koto_test\n\npackage host\nvar _ Host\n",
		"excluded.go":           "//go:build !koto_test\n\npackage host\nvar broken int = \"invalid\"\n",
		"tables/resume.json":    "[null,7]",
		"tables/deleted.json":   "[]",
		"table.txt":             table,
		"machine.go.proof.lean": "-- opaque Go embed data\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	replacements := map[string]string{"host.go": "host.txt", "deleted.go": "", "tables/resume.json": "table.txt", "tables/deleted.json": "", "tables/proof.json": "machine.go.proof.lean"}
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
	code, err := gogen.Generate(p, b)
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
	if len(evidence.EmbeddedOutputs) != 1 || evidence.EmbeddedOutputs["tables/proof.json"] != "certificate" {
		t.Fatalf("lost embedded certificate alias: %v", evidence.EmbeddedOutputs)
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
	if err := os.WriteFile(target, code, 0600); err != nil {
		t.Fatal(err)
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
