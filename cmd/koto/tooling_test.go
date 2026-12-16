// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/acceptance"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func TestToolingWithoutToolchains(t *testing.T) {
	binary := buildCLI(t)
	// Every following subprocess runs with neither Go nor elan available.
	t.Setenv("PATH", t.TempDir())
	run := func(input string, args ...string) (string, string, error) {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), binary, args...)
		cmd.Stdin = strings.NewReader(input)
		var stdout, stderr bytes.Buffer
		cmd.Stdout, cmd.Stderr = &stdout, &stderr
		err := cmd.Run()
		return stdout.String(), stderr.String(), err
	}
	usage, stderr, err := run("", "help")
	if err != nil || stderr != "" {
		t.Fatalf("help: %v; %s", err, stderr)
	}
	for _, command := range []string{"guide", "fmt", "doctor", "infer", "ir", "target", "relocate", "refine", "specialize", "check", "compile", "verify", "trace", "link"} {
		for _, args := range [][]string{{"help", command}, {command, "--help"}} {
			out, diagnostic, err := run("", args...)
			if err != nil || diagnostic != "" || !strings.Contains(out, "Usage: koto "+command) {
				t.Fatalf("help %v: %v; %s; %s", args, err, out, diagnostic)
			}
			if args[0] == "help" && (command == "target" || command == "specialize" || command == "refine") {
				for line := range strings.Lines(out) {
					form := strings.TrimSpace(strings.TrimPrefix(line, "Usage: "))
					if strings.HasPrefix(form, "koto ") && !strings.Contains(usage, "  "+form+"\n") {
						t.Errorf("missing from koto help: %s", form)
					}
				}
			}
		}
	}
	// A path expanded from an empty shell variable must not silently
	// select a different check. Diagnose it before opening any inputs.
	reject := func(want string, args ...string) {
		t.Helper()
		if out, diagnostic, err := run("", args...); err == nil || out != "" || !strings.Contains(diagnostic, want) {
			t.Errorf("invalid request %v: %v; %q; %s", args, err, out, diagnostic)
		}
	}
	for _, name := range []string{"-calls", "-replace", "-resize", "-discover"} {
		reject(name+" requires", "link", name, "", "room.json")
	}
	for _, name := range []string{"-admission", "-issuer", "-next-issuer", "-retry-policy", "-proof"} {
		reject(name+" requires", "trace", "-events", "cut.json", name+"=", "role.koto")
	}
	reject("-pool requires", "link", "-repeat", "-pool=", "room.json")
	reject("-applied requires", "link", "-discover", "policy.json", "-applied=", "pair.json")
	reject("-host-report requires", "relocate", "-check", "-host-report=", "-o", "resume.json", "old.kir", "new.kir")
	for _, mode := range []string{"-prefix", "-profile"} {
		reject("select only one", "specialize", "-cycle", mode, "-o", "report.json", "-")
	}
	reject("-cycle requires a koto/roles/1", "specialize", "-cycle", "-o", "cycle.json", "../../examples/identity.kir")
	reject("select only one", "specialize", "-cycle", "-growth", "-o", "report.json", "-")
	reject("-growth requires a koto/roles/1", "specialize", "-growth", "-o", "report.json", "../../examples/identity.kir")
	reject("-from requires -growth", "specialize", "-from", "old.kir", "-o", "report.json", "-")
	reject("-from requires a nonempty path", "specialize", "-growth", "-from=", "-o", "report.json", "-")
	reject("only one utility", "specialize", "-growth", "-from", "-", "-o", "report.json", "-")
	reject("-from-routes requires -growth and -routes", "specialize", "-growth", "-from-routes", "old.json", "-o", "report.json", "-")
	reject("-from-routes requires a .json policy", "specialize", "-growth", "-from-routes", "old.kir", "-routes", "new.json", "-o", "report.json", "-")
	reject("only one input", "specialize", "-growth", "-from-routes", "-", "-routes", "-", "-o", "report.json", "source.kir")
	reject("-routes requires -growth", "specialize", "-routes", "sites.json", "-o", "report.json", "-")
	reject("-routes requires a nonempty path", "specialize", "-growth", "-routes=", "-o", "report.json", "-")
	reject("only one utility", "specialize", "-growth", "-routes", "-", "-o", "report.json", "-")
	reject("select only one", "specialize", "-growth", "-routes", "sites.json", "-from", "old.kir", "-o", "report.json", "-")
	reject("-routes requires -block resume", "target", "-block", "round", "-routes", "sites.json", "-o", "block.go", "-")
	reject("without -routes", "target", "-block", "resume", "-routes", "sites.json", "-phase", "0", "-bind", "x.wasm", "-o", "table.json", "-")
	reject("select stem, period, round or resume", "target", "-block=lap", "-o", "block.go", "-")
	reject("-phase requires -block resume with -bind", "target", "-block=round", "-phase=0", "-bind", "x.wasm", "-o", "table.json", "-")
	reject("-phase requires -block resume with -bind", "target", "-block=resume", "-phase=1", "-o", "block.go", "-")
	reject("-block requires a koto/roles/1", "target", "-block", "period", "-o", "block.go", "../../examples/identity.kir")
	reject("-from requires -block round", "target", "-block", "period", "-from", "old.kir", "-o", "block.go", "-")
	reject("without -bind", "target", "-block", "round", "-from", "old.kir", "-bind", "x.wasm", "-o", "table.json", "-")
	reject("-o requires a nonempty path", "target", "-block", "stem", "-o=", "-")
	reject("-bind requires", "target", "-bind=", "-o", "client.ts", "utility.kir")
	reject("-layout requires", "refine", "-layout=", "-o", "proof.lean", "iox", "source.go")
	reject("-fifo or -placements", "link", "-fifo", "-placements", "room.json")
	reject("-fifo or -placements", "link", "-repeat", "-placements", "-fifo", "room.json")

	guide, err := os.ReadFile(filepath.Join("..", "..", "AGENTS.md"))
	if err != nil {
		t.Fatal(err)
	}
	rendered, diagnostic, err := run("", "guide")
	if err != nil || diagnostic != "" || rendered != string(guide) {
		t.Fatalf("packaged guide differs from AGENTS.md: %v; %s", err, diagnostic)
	}
	project := t.TempDir()
	if err := os.WriteFile(filepath.Join(project, "AGENTS.md"), []byte(rendered), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(project, "README.md"), []byte("[Project instructions](AGENTS.md)\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := acceptance.Static(project); err != nil {
		t.Fatalf("guide saved in a new project: %v", err)
	}
	source := "// sample\nsession none;return();"
	want := "// sample\nsession none;\nreturn ();\n"
	if out, diagnostic, err := run(source, "fmt", "-"); err != nil || out != want || diagnostic != "" {
		t.Fatalf("stdin formatting: %v; %q; %s", err, out, diagnostic)
	}
	draft := "protocol Vote {type Ballot=(ready:Bool);send Ballot(());close;return ();}"
	formatted := "protocol Vote {\n  type Ballot = (ready: Bool);\n  send Ballot(());\n  close;\n  return ();\n}\n"
	if out, diagnostic, err := run(draft, "fmt", "-"); err != nil || out != formatted || diagnostic != "" {
		t.Fatalf("protocol formatting: %v; %q; %s", err, out, diagnostic)
	}
	if _, diagnostic, err := run(formatted, "check", "-"); err == nil || !strings.Contains(diagnostic, `field "ready" expects Bool`) {
		t.Fatalf("protocol type check: %v; %s", err, diagnostic)
	}
	vote := filepath.Join(t.TempDir(), "vote.koto")
	if err := os.WriteFile(vote, []byte("protocol Vote {resource buffer packet;close;return ();}"), 0600); err != nil {
		t.Fatal(err)
	}
	if out, diagnostic, err := run("", "fmt", "-w", vote); err != nil || out != "" || diagnostic != "" {
		t.Fatalf("protocol file formatting: %v; %q; %s", err, out, diagnostic)
	}
	if contents, err := os.ReadFile(vote); err != nil || string(contents) != "protocol Vote {\n  resource buffer packet;\n  close;\n  return ();\n}\n" {
		t.Fatalf("formatted protocol: %v; %q", err, contents)
	}
	if _, diagnostic, err := run("", "check", vote); err == nil || !strings.Contains(diagnostic, "still owns 1 resources") {
		t.Fatalf("protocol ownership check: %v; %s", err, diagnostic)
	}
	if out, diagnostic, err := run(" \r\n[]", "check", "-json", "-"); err == nil || out != "" || !strings.Contains(diagnostic, "-: expected one koto/ir/1 image") {
		t.Fatalf("malformed image on stdin: %v; %q; %s", err, out, diagnostic)
	}
	path := filepath.Join(t.TempDir(), "source.koto")
	if err := os.WriteFile(path, []byte(source), 0640); err != nil {
		t.Fatal(err)
	}
	if out, _, err := run("", "fmt", path); err != nil || out != want {
		t.Fatalf("stdout formatting: %v; %q", err, out)
	}
	if out, diagnostic, err := run("", "fmt", "-check", path); err == nil || out != "" || !strings.Contains(diagnostic, "needs formatting") {
		t.Fatalf("format check: %v; %q; %s", err, out, diagnostic)
	}
	before, err := os.ReadFile(path)
	if err != nil || string(before) != source {
		t.Fatal("read-only formatting changed input")
	}
	if out, diagnostic, err := run("", "fmt", "-w", path); err != nil || out != "" || diagnostic != "" {
		t.Fatalf("write formatting: %v; %q; %s", err, out, diagnostic)
	}
	after, err := os.ReadFile(path)
	info, statErr := os.Stat(path)
	if err != nil || statErr != nil || string(after) != want || info.Mode().Perm() != 0640 {
		t.Fatal("write formatting failed to preserve mode or expected contents")
	}
	if out, diagnostic, err := run("", "fmt", "-check", path); err != nil || out != "" || diagnostic != "" {
		t.Fatalf("canonical check: %v; %q; %s", err, out, diagnostic)
	}
	if err := os.WriteFile(path, []byte("session none;"), 0640); err != nil {
		t.Fatal(err)
	}
	if out, _, err := run("", "fmt", "-w", path); err == nil || out != "" {
		t.Fatal("invalid input formatted")
	}
	after, err = os.ReadFile(path)
	if err != nil || string(after) != "session none;" {
		t.Fatal("failed formatting rewrote input")
	}
	for _, args := range [][]string{
		{"fmt"}, {"fmt", "-w", "-check", path}, {"fmt", "-w", "-"}, {"fmt", "-unknown"},
		{"doctor", "extra"}, {"doctor", "-timeout", "0"}, {"doctor", "-unknown"},
		{"check", "-json", "-timeout", "0", path}, {"compile", "-json"},
	} {
		if out, diagnostic, err := run("", args...); err == nil || out != "" || diagnostic == "" {
			t.Fatalf("invalid arguments %v: %v; %q; %s", args, err, out, diagnostic)
		}
	}
	if err := os.WriteFile(path, []byte(want), 0640); err != nil {
		t.Fatal(err)
	}
	if out, diagnostic, err := run("", "check", "-json", path); err == nil || out != "" || !strings.Contains(diagnostic, "Lean toolchains") {
		t.Fatalf("unchecked JSON published: %v; %q; %s", err, out, diagnostic)
	}
	out, diagnostic, err := run("", "doctor", "-json")
	var report struct {
		Format string
		Ready  bool
		Checks []struct{ Name, Error string }
	}
	if err == nil || !strings.Contains(diagnostic, "prerequisites failed") || json.Unmarshal([]byte(out), &report) != nil || report.Ready || report.Format != "koto/doctor/1" || len(report.Checks) != 2 {
		t.Fatalf("missing tools: %v; %s; %s", err, out, diagnostic)
	}
	for _, check := range report.Checks {
		if check.Error == "" {
			t.Fatalf("missing tool %s not reported", check.Name)
		}
	}
	if out, diagnostic, err := run("", "doctor"); err == nil || !strings.HasPrefix(out, "Koto; built with ") || !strings.Contains(diagnostic, "prerequisites failed") {
		t.Fatalf("text diagnosis: %v; %s; %s", err, out, diagnostic)
	}
	if err := os.WriteFile(path, []byte("session none;\nreturn missing;\n"), 0640); err != nil {
		t.Fatal(err)
	}
	if out, diagnostic, err := run("", "check", "-json", path); err == nil || out != "" || !strings.Contains(diagnostic, path+`:2:8: unbound value "missing"`) {
		t.Fatalf("unlocated return error: %v; %q; %s", err, out, diagnostic)
	}
	link := filepath.Join(filepath.Dir(path), "linked.koto")
	if err := os.Symlink(path, link); err != nil {
		t.Fatal(err)
	}
	if _, diagnostic, err := run("", "fmt", "-w", link); err == nil || !strings.Contains(diagnostic, "regular file") {
		t.Fatalf("symlink replacement accepted: %v; %s", err, diagnostic)
	}
}

func TestArtifactInputs(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	const lobby = "../../examples/lobby/referee/"
	const source = lobby + "single.kir"
	module := filepath.Join(dir, "review.wasm")
	if out, err := proofCommand(t, binary, "target", "-block", "resume", "-routes", lobby+"routes.json", "-o", module, source).CombinedOutput(); err != nil {
		t.Fatalf("build module: %v\n%s", err, out)
	}
	// Use real inputs so a missing check would publish a valid result.
	reject := func(path, example string, args ...string) {
		t.Helper()
		before, err := os.ReadFile(example)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, before, 0600); err != nil {
			t.Fatal(err)
		}
		cmd := proofCommand(t, binary, args...)
		if slices.Contains(args, "-") {
			input, err := os.Open(path)
			if err != nil {
				t.Fatal(err)
			}
			defer input.Close()
			cmd.Stdin = input
		}
		var diagnostic bytes.Buffer
		cmd.Stderr = &diagnostic
		if out, err := cmd.Output(); err == nil || len(out) != 0 || !strings.Contains(diagnostic.String(), "would overwrite input") {
			t.Errorf("%v: %v, %d stdout bytes, stderr %q", args, err, len(out), diagnostic.String())
		}
		if after, err := os.ReadFile(path); err != nil || !bytes.Equal(before, after) {
			t.Errorf("%v changed %s: %v", args, path, err)
		}
	}
	routes := filepath.Join(dir, "routes.json")
	reject(routes, lobby+"routes.json", "specialize", "-growth", "-routes", routes, "-o", dir+"/./routes.json", source)
	reject(routes, lobby+"routes.json", "specialize", "-growth", "-routes", "-", "-o", routes, source)
	reject(routes, lobby+"routes.json", "specialize", "-growth", "-from-routes", routes, "-routes", lobby+"return.json", "-o", routes, source)
	reject(routes, lobby+"routes.json", "target", "-block", "resume", "-routes", routes, "-bind", module, "-o", routes, source)
	if _, err := os.Stat(routes + ".proof.lean"); !os.IsNotExist(err) {
		t.Errorf("unexpected proof after rejection: %v", err)
	}
	// Replacing a distinct file with the same name and contents is valid.
	for _, check := range []string{"-check=false", "-check"} {
		cmd := proofCommand(t, binary, "specialize", check, "-growth", "-routes", lobby+"routes.json", "-o", routes, source)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("distinct report %s: %v\n%s", check, err, out)
		}
	}
	const execution = "../../examples/execution/"
	proof := filepath.Join(dir, "result.lean")
	reject(proof, execution+"release.json", "trace", "-events", proof, "-proof", proof, execution+"release.koto")
	reject(proof, execution+"exclusion.json", "refine", "-layout", proof, "-o", proof, "issuer", execution+"testdata/issuer.go")

	image := filepath.Join(dir, "live.kir")
	reject(image, "../../examples/branching/echo.koto", "ir", "-o", image, "-")
	// A collision with the companion must leave the image untouched too.
	alias := filepath.Join(dir, "keeper.koto")
	if err := os.Symlink(image+".proof.lean", alias); err != nil {
		t.Fatal(err)
	}
	reject(image+".proof.lean", "../../examples/penalty-kick/series/keeper.koto", "ir", "-o", image, alias)
	want, err := os.ReadFile("../../examples/branching/echo.koto")
	if err != nil {
		t.Fatal(err)
	}
	if got, err := os.ReadFile(image); err != nil || !bytes.Equal(got, want) {
		t.Fatalf("proof collision replaced the image: %v", err)
	}
}

func TestSpecializeStdin(t *testing.T) {
	binary := cliBinary(t)
	path := filepath.Join("..", "..", "examples", "roles.kir")
	source, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	result := filepath.Join(t.TempDir(), "prefix.json")
	run := func(input []byte, args ...string) (string, error) {
		args = append([]string{"specialize", "-prefix", "-fuel", "2", "-o", result}, args...)
		cmd := proofCommand(t, binary, args...)
		cmd.Stdin = bytes.NewReader(input)
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	if out, err := run(source, "-"); err != nil {
		t.Fatalf("specialize from stdin: %v\n%s", err, out)
	}
	if out, err := run(nil, "-check", path); err != nil {
		t.Fatalf("recheck from file: %v\n%s", err, out)
	}
	if out, err := run(append(bytes.Clone(source), ' '), "-check", "-"); err == nil || !strings.Contains(out, result+".proof.lean differs") {
		t.Fatalf("recheck with changed whitespace: %v\n%s", err, out)
	}
	if out, err := run(source, "-check", "-"); err != nil {
		t.Fatalf("recheck original bytes after rejection: %v\n%s", err, out)
	}
}

func checkSchedule(t *testing.T, binary, input, want, reject string, args ...string) string {
	t.Helper()
	dir := t.TempDir()
	cmd := proofCommand(t, binary, append([]string{"specialize", "-o", "schedule.json"}, args...)...)
	cmd.Dir, cmd.Stdin = dir, strings.NewReader(input)
	out, err := cmd.CombinedOutput()
	if reject != "" {
		if err == nil || !bytes.Contains(out, []byte(reject)) {
			t.Fatalf("want %q, got %v\n%s", reject, err, out)
		}
		if entries, err := os.ReadDir(dir); err != nil || len(entries) != 0 {
			t.Fatalf("unexpected files after rejection: %v %v", entries, err)
		}
		return ""
	}
	if err != nil {
		t.Fatalf("specialize: %v\n%s", err, out)
	}
	got, err := os.ReadFile(filepath.Join(dir, "schedule.json"))
	if err != nil || strings.TrimSpace(string(got)) != want {
		t.Fatalf("saved schedule: %v %s", err, got)
	}
	proof, err := os.ReadFile(filepath.Join(dir, "schedule.json.proof.lean"))
	if err != nil {
		t.Fatal(err)
	}
	return string(proof)
}

func TestRecurringRole(t *testing.T) {
	binary := cliBinary(t)
	const silent = `["koto/roles/1",["vote"],["app",["rec",0,0,["app",1,0]],["app",1,0]]]`
	program, err := os.ReadFile("../../examples/lobby/referee/growing.kir")
	if err != nil {
		t.Fatal(err)
	}
	aliased := strings.Replace(string(program), `["camera","score"]`, `["watch","watch"]`, 1)
	seed := strings.Replace(string(program), `["lam",0,0]`, `["lam",0,["app",2,0]]`, 1)
	for _, tc := range []struct {
		name, mode, input, fuel, want, reject string
	}{
		{"vote then wait", "-cycle", silent, "2", `{"entry_calls":0,"lap_calls":1,"period":[],"stem":["vote"]}`, ""},
		{"unfinished prefix", "-cycle", silent, "1", "", "no strict recurrence"},
		{"returned token", "-cycle", `["koto/roles/1",[],0]`, "4", "", "no strict recurrence"},
		{"captured argument", "-cycle", `["koto/roles/1",[],["app",["rec",0,0,["app",1,["app",["lam","Unit",1],"()"]]],0]]`,
			"2", "", "role body does not check"},
		{"same operation", "-growth", aliased, "0", `{"finish":["watch"],"increment":["watch"],"reports":1}`, ""},
		{"nonidentity seed", "-growth", seed, "0", "", "expected a growing role body with an identity seed"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			checkSchedule(t, binary, tc.input, tc.want, tc.reject, tc.mode, "-fuel", tc.fuel, "-")
		})
	}
}

func TestGrowthRebinding(t *testing.T) {
	binary := cliBinary(t)
	// Score every fourth request, then every sixth. The combined trace
	// visits four callback pairs but has twelve distinguishable phases.
	block := `["app",2,0]`
	for slot := 5; slot < 17; slot++ {
		block = fmt.Sprintf(`["app",%d,%s]`, slot, block)
	}
	source := func(names, increment string) string {
		return fmt.Sprintf(`["koto/roles/1",[%s],["app",["app",["rec",["arr",0,0],["arr",0,0],["lam",0,["app",["app",2,["lam",0,%s]],["app",1,0]]]],["lam",0,0]],0]]`, names, increment)
	}
	const four = `"view","view","view","score"`
	const six = `"view","view",` + four
	old := source(four+","+four+","+four, block)
	next := source(six+","+six, block)
	path := filepath.Join(t.TempDir(), "next.kir")
	if err := os.WriteFile(path, []byte(next), 0600); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ name, previous, reject string }{
		{"changed increment", source(six+","+six, `["app",5,["app",2,0]]`), "role bindings or source differ"},
		{"extra position", source(six+","+six+`,"view"`, block), "same number of role positions"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			checkSchedule(t, binary, tc.previous, "", tc.reject, "-growth", "-from", "-", path)
		})
	}
	want := `{"finish":[],"handoff":{"additional":3,"joint":12,"previous":4,"slots":[["view","view"],["score","view"],["view","score"],["score","score"]]},"increment":[` + six + "," + six + `],"reports":6}`
	proof := checkSchedule(t, binary, old, want, "", "-growth", "-from", "-", path)
	for _, pair := range [][2]string{{old + " ", next}, {old, next + " "}} {
		_, err := verify.RenderRelocationTable(t.Context(), proof, []byte(pair[0]), []byte(pair[1]))
		if err == nil || !strings.Contains(err.Error(), "source bytes differ") {
			t.Fatalf("replaying with a changed source: %v", err)
		}
	}
	module := filepath.Join(t.TempDir(), "shared.wasm")
	cmd := proofCommand(t, binary, "target", "-block", "round", "-from", "-", "-o", module, path)
	cmd.Stdin = strings.NewReader(old)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("shared target: %v\n%s", err, out)
	}
	if saved, err := os.ReadFile(module + ".proof.lean"); err != nil || string(saved) != proof {
		t.Fatalf("report and module require the same certificate: %v", err)
	}
	for _, tc := range []struct{ input, table string }{
		{old, `["view","score","view","score"]`},
		{next, `["view","view","score","score"]`},
	} {
		table := filepath.Join(t.TempDir(), "imports.json")
		cmd := proofCommand(t, binary, "target", "-block", "round", "-bind", module, "-o", table, "-")
		cmd.Stdin = strings.NewReader(tc.input)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("bind: %v\n%s", err, out)
		}
		if got, err := os.ReadFile(table); err != nil || strings.TrimSpace(string(got)) != tc.table {
			t.Fatalf("expected %s, got %s (%v)", tc.table, got, err)
		}
	}
}

func TestCheckedSourceReportAndDoctor(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	source := []byte("resource buffer payload; session !Bool.?Unit.end; send true; return false;")
	path := filepath.Join(dir, "source.koto")
	if err := os.WriteFile(path, source, 0600); err != nil {
		t.Fatal(err)
	}
	// An installed binary uses embedded proof inputs outside the source checkout.
	cmd := proofCommand(t, binary, "check", "-json", path)
	cmd.Dir = dir
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("check JSON: %v\n%s", err, output)
	}
	type checkReport struct {
		Format, Source       string
		SourceSHA256         string `json:"source_sha256"`
		Actions              int
		Result               lang.Value
		Required             []string `json:"required_bindings"`
		Residual             lang.Residual
		Proof                verify.Evidence
		Checked, Assumptions []string
	}
	var record checkReport
	if err := json.Unmarshal(output, &record); err != nil {
		t.Fatal(err)
	}
	if record.Format != "koto/check/1" || record.SourceSHA256 != verify.Digest(source) || record.Actions != 1 || record.Result != (lang.Value{Type: lang.Bool}) || len(record.Required) != 1 || record.Required[0] != "send.bool" || len(record.Residual.Resources) != 1 || record.Residual.Resources[0].Name != "payload" || !record.Residual.HasSession || len(record.Residual.Session) != 1 || record.Residual.Session[0] != (lang.SessionAction{Type: lang.Unit}) || record.Proof.CertificateSHA256 == "" || record.Proof.InputsSHA256 == "" || len(record.Checked) == 0 || len(record.Assumptions) == 0 {
		t.Fatalf("incomplete source report: %s", output)
	}
	cmd = proofCommand(t, binary, "check", "-json", "-")
	cmd.Dir = dir
	cmd.Stdin = bytes.NewReader(source)
	output, err = cmd.CombinedOutput()
	var piped checkReport
	if err != nil || json.Unmarshal(output, &piped) != nil || piped.Source != "-" || record.Source != path {
		t.Fatalf("stdin check: %v\n%s", err, output)
	}
	piped.Source = record.Source
	if !reflect.DeepEqual(piped, record) {
		t.Fatalf("stdin and file reports differ: %#v, %#v", piped, record)
	}
	before := append([]byte(nil), source...)
	after, err := os.ReadFile(path)
	if err != nil || !bytes.Equal(before, after) {
		t.Fatal("checking rewrote input")
	}
	cmd = exec.CommandContext(t.Context(), binary, "doctor", "-json")
	cmd.Dir = dir
	output, err = cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("doctor: %v\n%s", err, output)
	}
	var report struct {
		Ready  bool
		Scope  string
		Inputs string `json:"proof_inputs_sha256"`
	}
	if err := json.Unmarshal(output, &report); err != nil || !report.Ready || report.Inputs != record.Proof.InputsSHA256 || !strings.Contains(report.Scope, "tool availability only") {
		t.Fatalf("doctor: %v\n%s", err, output)
	}
}
