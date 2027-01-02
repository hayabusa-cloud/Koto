// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func cliBinary(t *testing.T) string {
	t.Helper()
	selector, err := fs.ReadFile(koto.ProofFiles(), "lean-toolchain")
	if err != nil {
		t.Fatal(err)
	}
	installed, err := exec.CommandContext(t.Context(), "elan", "toolchain", "list").Output()
	found := false
	for line := range strings.SplitSeq(string(installed), "\n") {
		fields := strings.Fields(line)
		if len(fields) > 0 && fields[0] == strings.TrimSpace(string(selector)) {
			found = true
		}
	}
	if err != nil || !found {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal("pinned Lean toolchain is required")
		}
		t.Skip("pinned Lean toolchain unavailable")
	}
	return buildCLI(t)
}

func buildCLI(t *testing.T) string {
	t.Helper()
	t.Setenv("GOWORK", "off")
	binary := filepath.Join(t.TempDir(), "koto")
	cmd := exec.CommandContext(t.Context(), "go", "build", "-buildvcs=false", "-o", binary, ".")
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, output)
	}
	return binary
}

// A fresh proof build gets the remaining Go test budget, just as it does
// when the distribution validator invokes the CLI directly.
func proofCommand(t *testing.T, binary string, args ...string) *exec.Cmd {
	t.Helper()
	if deadline, ok := t.Deadline(); ok {
		remaining := time.Until(deadline)
		if remaining <= 0 {
			t.Fatal("test deadline expired before starting Koto")
		}
		args = slices.Concat([]string{args[0], "-timeout", remaining.String()}, args[1:])
	}
	return exec.CommandContext(t.Context(), binary, args...)
}

func TestProofCommandUsesTestDeadline(t *testing.T) {
	deadline, bounded := t.Deadline()
	before := time.Until(deadline)
	cmd := proofCommand(t, "koto", "check", "-json", "source.koto")
	if !bounded {
		if !slices.Equal(cmd.Args, []string{"koto", "check", "-json", "source.koto"}) {
			t.Fatal(cmd.Args)
		}
		return
	}
	if len(cmd.Args) != 6 || cmd.Args[2] != "-timeout" || !slices.Equal(cmd.Args[4:], []string{"-json", "source.koto"}) {
		t.Fatal(cmd.Args)
	}
	budget, err := time.ParseDuration(cmd.Args[3])
	if err != nil || budget < time.Until(deadline) || budget > before {
		t.Fatalf("timeout %q is outside the remaining test budget", cmd.Args[3])
	}
}

func TestVerifySavedArtifacts(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	// The package clause leaves the predeclared bool type in scope.
	files := map[string][]byte{
		"go.mod":      []byte("module test.local/verify\ngo 1.27\n"),
		"host.go":     []byte("package bool\nimport \"embed\"\n//go:embed *.json\nvar assets embed.FS\ntype Host struct{}\nfunc (*Host) SendBool(bool)(uint64,error){return 0,nil}\nfunc (*Host) close()(uint64,error){return 0,nil}\n"),
		"resume.json": []byte("[null,6]\n"),
		"source.koto": []byte("session !Bool.end; send true; close; return true;"),
		"host.json":   []byte(`{"package":"bool","machine":"Machine","host":"Host","methods":{"send.bool":"SendBool","close":"close"}}`),
	}
	write := func(name string, data []byte) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	for name, data := range files {
		write(name, data)
	}
	args := []string{"compile", "-binding", filepath.Join(dir, "host.json"), "-host", dir, "-o", filepath.Join(dir, "machine.go"), filepath.Join(dir, "source.koto")}
	cmd := proofCommand(t, binary, args...)
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile: %v\n%s", err, output)
	}
	for _, name := range []string{"machine.go", "machine.go.proof.lean", "machine.go.json"} {
		data, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			t.Fatal(err)
		}
		files[name] = data
	}
	args[0], args[5] = "check", "-target"
	run := func(t *testing.T, want string) {
		t.Helper()
		before := make(map[string][]byte)
		for name := range files {
			data, err := os.ReadFile(filepath.Join(dir, name))
			if err != nil {
				t.Fatal(err)
			}
			before[name] = data
		}
		cmd := proofCommand(t, binary, args...)
		output, err := cmd.CombinedOutput()
		if want == "" {
			if err != nil || !strings.Contains(string(output), "verified ") {
				t.Fatalf("verify: %v\n%s", err, output)
			}
		} else if err == nil || !strings.Contains(string(output), want) {
			t.Fatalf("expected %q: %v\n%s", want, err, output)
		}
		for name, data := range before {
			after, err := os.ReadFile(filepath.Join(dir, name))
			if err != nil || !bytes.Equal(data, after) {
				t.Fatalf("verification changed %s", name)
			}
		}
	}
	run(t, "")
	t.Run("overlay removes the report from the embedded filesystem", func(t *testing.T) {
		overlay := filepath.Join(t.TempDir(), "overlay.json")
		data, err := json.Marshal(struct{ Replace map[string]string }{map[string]string{filepath.Join(dir, "machine.go.json"): ""}})
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(overlay, data, 0600); err != nil {
			t.Fatal(err)
		}
		t.Setenv("GOFLAGS", "-overlay="+overlay)
		run(t, `host_typing.embedded_outputs["machine.go.json"] appears only in the saved report`)
	})
	editRecord := func(change func(map[string]any)) []byte {
		t.Helper()
		var record map[string]any
		if err := json.Unmarshal(files["machine.go.json"], &record); err != nil {
			t.Fatal(err)
		}
		change(record)
		data, err := json.Marshal(record)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	otherArch := "arm64"
	if runtime.GOARCH == otherArch {
		otherArch = "amd64"
	}
	for _, tc := range []struct {
		name, file, want string
		data             []byte
	}{
		{"source", "source.koto", "source changed", append(bytes.Clone(files["source.koto"]), []byte(" // edit\n")...)},
		{"binding", "host.json", "binding changed", append(bytes.Clone(files["host.json"]), '\n')},
		{"host", "host.go", `host_typing.source_sha256["host.go"] differs`, append(bytes.Clone(files["host.go"]), []byte("// edit\n")...)},
		{"method", "machine.go.json", `host_typing.methods["close"] differs`, editRecord(func(r map[string]any) {
			r["host_typing"].(map[string]any)["methods"].(map[string]any)["close"] = "func()"
		})},
		{"Go target", "machine.go.json", "saved Go target linux/" + otherArch + " differs from current target " + runtime.GOOS + "/" + runtime.GOARCH, editRecord(func(r map[string]any) {
			host := r["host_typing"].(map[string]any)
			host["goos"], host["goarch"] = "linux", otherArch
		})},
		{"changed resume address", "resume.json", `host_typing.embedded_sha256["resume.json"] differs`, []byte("[null,7]\n")},
		{"earlier report without embedded files", "machine.go.json", `host_typing.embedded_sha256["host.json"] appears only in the current build`, editRecord(func(r map[string]any) { delete(r["host_typing"].(map[string]any), "embedded_sha256") })},
		{"changed output role", "machine.go.json", `host_typing.embedded_outputs["machine.go.json"] differs`, editRecord(func(r map[string]any) {
			r["host_typing"].(map[string]any)["embedded_outputs"].(map[string]any)["machine.go.json"] = "target"
		})},
		{"self-embedded report bytes", "machine.go.json", "embedded compilation report", append(bytes.Clone(files["machine.go.json"]), '\n')},
		{"target bytes", "machine.go", "target changed", append(bytes.Clone(files["machine.go"]), []byte("// edit\n")...)},
		{"target control", "machine.go", "outside the admitted", bytes.Replace(files["machine.go"], []byte("err != nil"), []byte("err == nil"), 1)},
		{"certificate", "machine.go.proof.lean", "certificate does not match", append(bytes.Clone(files["machine.go.proof.lean"]), []byte("\n#error \"UNTRUSTED_CERTIFICATE_EXECUTED\"\n")...)},
		{"format", "machine.go.json", "format changed", editRecord(func(r map[string]any) { r["format"] = "unrecognized" })},
		{"assumptions", "machine.go.json", "assumptions changed", editRecord(func(r map[string]any) { r["assumptions"] = []string{} })},
		{"claims", "machine.go.json", "checked claims changed", editRecord(func(r map[string]any) { r["checked"] = []string{"all runtime behavior proved"} })},
		{"two claim lists", "machine.go.json", `duplicate field at "/checked"`, bytes.Replace(files["machine.go.json"], []byte(`"checked":`), []byte(`"checked":["all runtime behavior proved"],"checked":`), 1)},
		{"residual", "machine.go.json", "residual obligations changed", editRecord(func(r map[string]any) { r["residual"].(map[string]any)["HasSession"] = true })},
		{"toolchain", "machine.go.json", "Lean toolchain changed", editRecord(func(r map[string]any) { r["proof"].(map[string]any)["toolchain"] = "other" })},
		{"proof inputs", "machine.go.json", "proof inputs changed", editRecord(func(r map[string]any) { r["proof"].(map[string]any)["inputs_sha256"] = "stale" })},
		{"certificate digest", "machine.go.json", "certificate digest changed", editRecord(func(r map[string]any) { r["proof"].(map[string]any)["certificate_sha256"] = "stale" })},
		{"unknown field", "machine.go.json", "unknown field", editRecord(func(r map[string]any) { r["unrecognized"] = true })},
		{"extra record", "machine.go.json", "one JSON object", append(bytes.Clone(files["machine.go.json"]), []byte("{}")...)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for name, data := range files {
				write(name, data)
			}
			write(tc.file, tc.data)
			run(t, tc.want)
		})
	}
	t.Run("self-consistent false claim", func(t *testing.T) {
		for name, data := range files {
			write(name, data)
		}
		p, err := lang.ReadEndpoint("source.koto", files["source.koto"])
		if err != nil {
			t.Fatal(err)
		}
		_, out, err := p.Check()
		if err != nil {
			t.Fatal(err)
		}
		binding, err := gogen.ReadBinding(bytes.NewReader(files["host.json"]), p.Program, nil)
		if err != nil {
			t.Fatal(err)
		}
		wrong := bytes.Replace(files["machine.go"], []byte("SendBool(true)"), []byte("SendBool(false)"), 1)
		actions, err := gogen.RecognizeDirect(wrong, p.Program, binding)
		if err != nil {
			t.Fatal(err)
		}
		certificate := lang.Certificate(p, out.Residual, actions)
		certificate = p.HostCertificate(certificate, nil, false, true, files["host.json"], wrong)
		write("machine.go", wrong)
		write("machine.go.proof.lean", []byte(certificate))
		// The host embeds its own report. Preserve its canonical byte layout
		// so the changed target and claim reach the independent Lean check.
		report := bytes.Replace(files["machine.go.json"], []byte(verify.Digest(files["machine.go"])), []byte(verify.Digest(wrong)), 1)
		report = bytes.Replace(report, []byte(verify.Digest(files["machine.go.proof.lean"])), []byte(verify.Digest([]byte(certificate))), 1)
		write("machine.go.json", report)
		run(t, "Lean validation")
	})
}

func TestCheckSavedRelocation(t *testing.T) {
	binary := cliBinary(t)
	examples := filepath.Join("..", "..", "examples", "branching")
	oldFile := filepath.Join(examples, "echo.kir")
	newFile := filepath.Join(examples, "echo-revised.kir")
	read := func(path string) lang.Endpoint {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		e, err := lang.ReadEndpoint(path, data)
		if err != nil {
			t.Fatal(err)
		}
		return e
	}
	cert, err := lang.RelocationPath([]lang.Endpoint{read(oldFile), read(newFile)})
	if err != nil {
		t.Fatal(err)
	}
	const rows = "[null,8,7,6,5,null,null,null,null]\n"
	wrong := strings.Replace(rows, ",7,", ",3,", 1)
	for _, tc := range []struct {
		name, table, proof, want string
		withReport, outside      bool
	}{
		{"wrong destination", wrong, cert, "resume.json differs from the checked projection", false, false},
		{"changed companion", rows, cert + "\n", "resume.json.proof.lean differs from the checked projection", false, false},
		{"different bytes in the Go host", rows, cert, "differs from the certified resume table", true, false},
		{"same bytes outside the host", rows, cert, "outside the host package", true, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			host := t.TempDir()
			path := filepath.Join(host, "resume.json")
			if tc.outside {
				// The host embeds these bytes as backup.json in its own directory.
				path = parentAlias(t, host, t.TempDir()) + "/backup.json"
			}
			files := map[string]string{path: tc.table, path + ".proof.lean": tc.proof}
			args := []string{"relocate", "-check", "-o", path}
			if tc.withReport {
				report := filepath.Join(host, "role.go.json")
				data, err := json.Marshal(map[string]gogen.HostEvidence{"host_typing": {Embedded: map[string]string{
					"resume.json": verify.Digest([]byte(wrong)), "backup.json": verify.Digest([]byte(rows)),
				}}})
				if err != nil {
					t.Fatal(err)
				}
				files[report] = string(data)
				args = append(args, "-host-report", report)
			}
			for f, contents := range files {
				if err := os.WriteFile(f, []byte(contents), 0600); err != nil {
					t.Fatal(err)
				}
			}
			cmd := proofCommand(t, binary, append(args, oldFile, newFile)...)
			out, err := cmd.CombinedOutput()
			if err == nil || !strings.Contains(string(out), tc.want) {
				t.Fatalf("saved relocation accepted or wrong diagnostic: %v\n%s", err, out)
			}
			for f, contents := range files {
				got, err := os.ReadFile(f)
				if err != nil || string(got) != contents {
					t.Fatalf("check changed %s: %v", f, err)
				}
			}
		})
	}
}

func TestRelocateEndpointSource(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	run := func(stdin []byte, wantError string, args ...string) string {
		t.Helper()
		cmd := proofCommand(t, binary, append([]string{"relocate"}, args...)...)
		cmd.Stdin = bytes.NewReader(stdin)
		out, err := cmd.CombinedOutput()
		if wantError != "" {
			if err == nil || !strings.Contains(string(out), wantError) {
				t.Fatalf("relocate %v: want %q, got %v\n%s", args, wantError, err, out)
			}
		} else if err != nil {
			t.Fatalf("relocate %v: %v\n%s", args, err, out)
		}
		return string(out)
	}

	striker := filepath.Join("..", "..", "examples", "penalty-kick", "left.koto")
	original := read(striker)
	revised := bytes.Replace(original, []byte("return goal;"), []byte("return true;"), 1)
	table := filepath.Join(dir, "resume.json")
	run(revised, "", "-o", table, striker, "-")
	if got := string(read(table)); got != "[null,null,2,3,null,null]\n" {
		t.Fatalf("only the goal branch should admit the change, got %s", got)
	}
	run(revised, "no matching continuation at old address 4", "-pc", "4", "-o", filepath.Join(dir, "save.lean"), striker, "-")
	edited := append([]byte("// same player\n"), original...)
	if _, err := verify.RenderRelocationTable(t.Context(), string(read(table+".proof.lean")), edited, revised); err == nil || !strings.Contains(err.Error(), "source file differs") {
		t.Fatalf("table replay with an edited original: %v", err)
	}

	// The installed image places the true branch's close at 7. The direct
	// source target places it at 2. Verify both directions and input kinds.
	branching := filepath.Join("..", "..", "examples", "branching")
	t.Run("explain a refused address in the installed layout", func(t *testing.T) {
		old := filepath.Join(branching, "echo.kir")
		next := filepath.Join(branching, "echo-revised.kir")
		out := run(nil, "replacement address 3 diverges after [close, release payload]", "-pc", "6", "-o", filepath.Join(dir, "refused.lean"), old, next)
		if !strings.Contains(out, "offers differ at addresses 8 and 1 (return false vs return true)") {
			t.Fatalf("missing conflicting returns at the installed addresses: %s", out)
		}
	})
	echo := filepath.Join(branching, "echo.koto")
	relocated := filepath.Join(branching, "echo-relocated.kir")
	image := read(relocated)
	run(image, "", "-o", table, echo, "-")
	if got := string(read(table)); got != "[0,8,7,6,5,4,3,2,1]\n" {
		t.Fatalf("lost installed image addresses: %s", got)
	}
	// Move into the reversed layout, back to source addresses and finally
	// into the installed image. The last move must use the restored address.
	run(image, "", "-via", relocated, "-via", echo, "-o", table, echo, "-")
	if got := string(read(table)); got != "[0,8,7,6,5,4,3,2,1]\n" {
		t.Fatalf("wrong address after successive moves: %s", got)
	}
	change := filepath.Join(dir, "close.lean")
	if got := run(image, "", "-pc", "7", "-o", change, "-", echo); got != "resume at 2 (old address 7)\n" {
		t.Fatalf("unexpected destination: %s", got)
	}
	run(image, "", "-check", "-pc", "7", "-o", change, "-", echo)
	updatedEcho := append([]byte("// same echo\n"), read(echo)...)
	if _, err := verify.CheckReplacement(t.Context(), string(read(change)), image, updatedEcho); err == nil || !strings.Contains(err.Error(), "source file differs") {
		t.Fatalf("single-address replay with an edited revision: %v", err)
	}

	t.Run("history through an ignored vote and a release", func(t *testing.T) {
		const prefix = "resource buffer ballot; session ?Bool.end; "
		const tail = " close; release ballot; return true;"
		const plain = prefix + "recv Bool;" + tail
		const named = prefix + "recv Bool as vote;" + tail
		// The old receive ignores the vote. The replacement stores two
		// copies of close, release and return, chosen by the actual vote.
		split := []byte(`["koto/ir/1","` + named + `",[
			["branch",1,4],["close",2],["release",0,3],["return",true],
			["close",5],["release",0,6],["return",true]]]`)
		old := filepath.Join(dir, "plain.koto")
		if err := os.WriteFile(old, []byte(plain), 0600); err != nil {
			t.Fatal(err)
		}
		history := filepath.Join(dir, "history.json")
		run(split, "", "-history", "-o", history, old, "-")
		run(split, "", "-history", "-check", "-o", history, old, "-")
		if got := string(read(history)); got != "[[[0,1,0]],[[1,0,0],[4,1,1]],[[2,0,0],[5,1,1]],[[3,0,0],[6,1,1]]]\n" {
			t.Fatalf("lost the vote before release or return: %s", got)
		}
		// Only false differs. Checking just the true successor would accept it.
		changed := strings.Replace(named, "return true", "return vote", 1)
		out := run([]byte(changed), "history diverges after [recv false, close, release ballot]", "-history", "-o", history, old, "-")
		if !strings.Contains(out, "return true vs return false") {
			t.Fatalf("missing conflicting verdicts: %s", out)
		}
		rebound := strings.Replace(plain, "buffer", "fd", 1)
		run([]byte(rebound), "changes the declared resource bindings", "-history", "-o", history, old, "-")
		run(split, "", "-history", "-o", history, "-", old)
		if got := string(read(history)); got != "[[[0,0,0]],[[1,0,0]],[[2,0,0]],[[3,0,0]],[[1,0,0]],[[2,0,0]],[[3,0,0]]]\n" {
			t.Fatalf("the reverse move should need no tag: %s", got)
		}
	})

	t.Run("a trace position indexes the installed machine", func(t *testing.T) {
		const source = "session ?Bool.!Bool.end; recv Bool as vote; send vote; close; return ();"
		const cut = `{"requests":[],"events":[{"kind":"poll","progress":1,"control":"ok","value":true},{"kind":"poll","progress":1,"control":"ok"}]}`
		dir := t.TempDir()
		for name, data := range map[string]string{
			"vote.koto": source,
			"cut.json":  cut,
			"go.mod":    "module example.org/room\n\ngo 1.27\n",
			"host.json": `{"package":"room","machine":"Vote","host":"Host","methods":{"recv.bool":"Receive","send.bool":"Send","close":"Close"}}`,
			"host.go": `package room
type Host struct{}
func (*Host) Receive() (bool, uint64, error) { return true, 1, nil }
func (*Host) Send(bool) (uint64, error) { return 1, nil }
func (*Host) Close() (uint64, error) { return 0, nil }
`,
		} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
				t.Fatal(err)
			}
		}
		invoke := func(args ...string) []byte {
			t.Helper()
			cmd := proofCommand(t, binary, args...)
			cmd.Dir = dir
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("koto %v: %v\n%s", args, err, out)
			}
			return out
		}
		invoke("ir", "-o", "vote.kir", "vote.koto")
		invoke("relocate", "-o", "resume.json", "vote.koto", "vote.kir")
		var resume []int
		if err := json.Unmarshal(read(filepath.Join(dir, "resume.json")), &resume); err != nil {
			t.Fatal(err)
		}
		image, err := lang.ReadEndpoint("vote.kir", read(filepath.Join(dir, "vote.kir")))
		if err != nil {
			t.Fatal(err)
		}
		var machine []byte
		for _, input := range []string{"vote.koto", "vote.kir"} {
			var record struct{ Execution struct{ Position int } }
			if err := json.Unmarshal(invoke("trace", "-events", "cut.json", input), &record); err != nil {
				t.Fatal(err)
			}
			// An expanded true arm would resume on the false send in the compact image.
			pc := record.Execution.Position
			if pc >= len(resume) || resume[pc] != pc || pc >= len(image.Image) || image.Image[pc].Action.Kind != "close" {
				t.Fatalf("%s: position %d should resume at close, table %v", input, pc, resume)
			}
			invoke("compile", "-binding", "host.json", "-host", ".", "-o", "vote.go", input)
			got := read(filepath.Join(dir, "vote.go"))
			if machine != nil && !bytes.Equal(machine, got) {
				t.Fatal("the bound Go machine changed on export")
			}
			machine = got
		}
	})

	t.Run("successive moves need different votes", func(t *testing.T) {
		source := func(bit string) []byte {
			return []byte("session ?Bool.!Bool.end; recv Bool as vote; send " + bit + "; close; return ();\n")
		}
		first, last := filepath.Join(dir, "always.koto"), filepath.Join(dir, "never.koto")
		middle := filepath.Join(dir, "vote.koto")
		for path, bit := range map[string]string{first: "true", middle: "vote", last: "false"} {
			if err := os.WriteFile(path, source(bit), 0600); err != nil {
				t.Fatal(err)
			}
		}
		run(nil, "", "-o", table, first, last)
		if got := string(read(table)); got != "[null,null,null,null]\n" {
			t.Fatalf("opposite decisions admitted a direct move: %s", got)
		}
		// Always-yes and echo agree on a yes. Echo and always-no agree on a
		// no. Only the close and return survive both changes in order.
		args := []string{"-via", "-", "-o", table, first, last}
		run(source("vote"), "", args...)
		if got := string(read(table)); got != "[null,null,2,3]\n" {
			t.Fatalf("wrong composed table: %s", got)
		}
		run(source("vote"), "", append([]string{"-check"}, args...)...)
		cert := string(read(table + ".proof.lean"))
		if _, err := verify.RenderRelocationTable(t.Context(), cert, source("true"), source("false"), source("false")); err == nil || !strings.Contains(err.Error(), "source file differs") {
			t.Fatalf("replayed with another intermediate: %v", err)
		}
		// Exchange just the first two intermediates. In the second order
		// always-yes must move directly to always-no, which refuses every row.
		vote := source("vote")
		run(vote, "", "-via", first, "-via", middle, "-via", last, "-o", table, first, "-")
		if got := string(read(table)); got != "[null,null,3,4]\n" {
			t.Fatalf("lost the close and return in the final layout: %s", got)
		}
		run(vote, "", "-via", middle, "-via", first, "-via", last, "-o", table, first, "-")
		if got := string(read(table)); got != "[null,null,null,null]\n" {
			t.Fatalf("skipped a refused intermediate move: %s", got)
		}
		// Substituting the first table and its safety proof still preserves
		// behavior. Only the equation for the selected path rules it out.
		cert = string(read(table + ".proof.lean"))
		shortcut := strings.NewReplacer(
			"[Hop2.rows, Hop3.rows, Hop4.rows].foldl LiveRevision.fuse Hop1.rows", "Hop1.rows",
			"Hop1.valid |>.fuse Hop2.valid |>.fuse Hop3.valid |>.fuse Hop4.valid", "Hop1.valid",
		).Replace(cert)
		yes := source("true")
		_, err := verify.RenderRelocationTable(t.Context(), shortcut, yes, vote, yes, source("false"), vote)
		if err == nil || !strings.Contains(err.Error(), "unsolved goals") || !strings.Contains(err.Error(), "path_exact") {
			t.Fatalf("expected the selected path proof to reject the shortcut: %v", err)
		}
		run(nil, striker+": replacement changes the initial session", "-via", first, "-via", striker, "-o", table, first, last)
		run(nil, "finite endpoints", "-via", "../../examples/prize/north.koto", "-o", table, first, last)
		run(nil, "only one endpoint", "-via", "-", "-o", table, "-", last)
		run(nil, "finite resume table", "-via", first, "-pc", "0", "-o", change, first, last)
	})
}
