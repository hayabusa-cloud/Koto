// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package targets_test

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/lang"
)

// The expected triples are written from the source contracts. The
// native checks exercise each address and every commitment/Boolean class.
type row struct{ offer, yes, no int }

func assertions(rows []row, prefix string) string {
	var b strings.Builder
	for pc := -1; pc <= len(rows); pc++ {
		valid := pc >= 0 && pc < len(rows)
		offer := -1
		if valid {
			offer = rows[pc].offer
		}
		fmt.Fprintf(&b, "%sKotoOffer(%d) == %d &&\n", prefix, pc, offer)
		if valid {
			// Both flags accept arbitrary nonzero i32 words.
			fmt.Fprintf(&b, "%sKotoNext(%d,-1,2) == %d &&\n", prefix, pc, rows[pc].yes)
			fmt.Fprintf(&b, "%sKotoNext(%d,2,0) == %d &&\n", prefix, pc, rows[pc].no)
		}
		for committed := range 2 {
			for received := range 2 {
				next := -1
				if valid {
					switch {
					case committed == 0:
						next = pc
					case received == 1:
						next = rows[pc].yes
					default:
						next = rows[pc].no
					}
				}
				fmt.Fprintf(&b, "%sKotoNext(%d,%d,%d) == %d &&\n", prefix, pc, committed, received, next)
			}
		}
	}
	return b.String() + "true"
}

func run(t *testing.T, dir, tool string, args ...string) string {
	t.Helper()
	cmd := exec.CommandContext(t.Context(), tool, args...)
	cmd.Dir = dir
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%s %v: %v\n%s", tool, args, err, output)
	}
	return string(output)
}

func write(t *testing.T, dir, name, data string) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
}

func execute(t *testing.T, dir, ext string, rows []row) {
	t.Helper()
	executeProbe(t, dir, ext, func(prefix string) string { return assertions(rows, prefix) })
}

func executeProbe(t *testing.T, dir, ext string, check func(string) string) {
	t.Helper()
	switch ext {
	case "go":
		write(t, dir, "endpoint_test.go", "package endpoint\nimport \"testing\"\nfunc TestABI(t *testing.T) { if !("+check("")+") { t.Fatal(\"address or offer\") } }")
		run(t, dir, "go", "test", "endpoint.go", "endpoint_test.go")
	case "hpp":
		write(t, dir, "probe.cpp", "#include \"endpoint.hpp\"\nint main(){ return ("+check("koto::")+") ? 0 : 1; }")
		probe := filepath.Join(dir, "probe")
		run(t, dir, "c++", "-std=c++17", "-Wall", "-Werror", "-o", probe, "probe.cpp")
		run(t, dir, probe)
	case "cs":
		write(t, dir, "Probe.cs", "public class Probe { public static int Main(){ return ("+check("KotoEndpoint.")+") ? 0 : 1; }}")
		runCSharp(t, dir)
	case "ts", "wasm":
		load := "import {KotoOffer,KotoNext} from './endpoint.ts';\n"
		if ext == "wasm" {
			load = "import {readFileSync} from 'node:fs';\nconst {instance} = await WebAssembly.instantiate(readFileSync(new URL('./endpoint.wasm',import.meta.url)));\nconst {KotoOffer,KotoNext}=instance.exports;\n"
		} else {
			t.Run("strict", func(t *testing.T) {
				tsc, err := exec.LookPath("tsc")
				if err != nil {
					t.Skip("strict TypeScript checking requires tsc")
				}
				run(t, dir, tsc, "--strict", "--noUncheckedIndexedAccess", "--noEmit", "--target", "ES2022", "endpoint.ts")
			})
		}
		write(t, dir, "probe.mjs", load+"if (!("+check("")+")) process.exit(1);\n")
		run(t, dir, "node", "probe.mjs")
	default:
		t.Fatalf("unknown target extension %q", ext)
	}
}

func runCSharp(t *testing.T, dir string) {
	t.Helper()
	sdks := strings.Fields(run(t, dir, "dotnet", "--version"))
	if len(sdks) == 0 {
		t.Fatal("the C# probe requires a .NET SDK")
	}
	major, _, _ := strings.Cut(sdks[0], ".")
	if _, err := strconv.Atoi(major); err != nil {
		t.Fatal(err)
	}
	write(t, dir, "probe.csproj", `<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net`+major+`.0</TargetFramework></PropertyGroup></Project>`)
	write(t, dir, "NuGet.Config", `<configuration><packageSources><clear/></packageSources></configuration>`)
	run(t, dir, "dotnet", "run", "--project", "probe.csproj")
}

func endpointCertificate(t *testing.T, path string, input []byte) string {
	t.Helper()
	role, err := lang.ReadRole(path, input)
	if err != nil {
		t.Fatal(err)
	}
	if role != nil {
		return role.Certificate(role.Code, true, true)
	}
	e, err := lang.ReadEndpoint(path, input)
	if err != nil {
		t.Fatal(err)
	}
	tree, out, err := e.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	return lang.TargetCertificate(e, tree, out, e.Graph(tree))
}

func TestNativeTargets(t *testing.T) {
	selected := os.Getenv("KOTO_NATIVE_TARGETS")
	if selected == "" {
		if os.Getenv("KOTO_REQUIRE_LEAN") != "1" {
			t.Skip("select installed target toolchains with KOTO_NATIVE_TARGETS=go,hpp,cs,ts,wasm")
		}
		selected = "go"
	}
	extensions := strings.Split(selected, ",")
	root := t.TempDir()
	if err := os.CopyFS(root, koto.ProofFiles()); err != nil {
		t.Fatal(err)
	}
	run(t, root, "lake", "build", "Proof")
	echo, err := os.ReadFile(filepath.Join("..", "branching", "echo.kir"))
	if err != nil {
		t.Fatal(err)
	}
	trapSource, err := os.ReadFile(filepath.Join("..", "branching", "trap.koto"))
	if err != nil {
		t.Fatal(err)
	}
	trap, err := lang.ReadEndpoint("trap.koto", trapSource)
	if err != nil {
		t.Fatal(err)
	}
	trapTree, _, err := trap.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	keeper, err := os.ReadFile(filepath.Join("..", "penalty-kick", "series", "keeper.koto"))
	if err != nil {
		t.Fatal(err)
	}
	role, err := lang.ReadRole("keeper.koto", keeper)
	if err != nil || role == nil {
		t.Fatalf("keeper role: %v", err)
	}
	gateSource, err := os.ReadFile(filepath.Join("..", "framed", "gate", "gate.koto"))
	if err != nil {
		t.Fatal(err)
	}
	gate, err := lang.ReadRole("gate.koto", gateSource)
	if err != nil || gate == nil || gate.Contract == nil {
		t.Fatalf("gate service: %v", err)
	}
	const unit = "resource fd a; resource buffer b; session !Unit.?Unit.?Bool.end; let stored = b; send (); recv Unit; recv Bool; close; let final = stored; release final; release a; return ();"
	unitImage := lang.EncodeImage(unit, []lang.Instruction{
		{Kind: "action", Action: lang.Action{Kind: "send", Value: lang.Value{Type: lang.Unit}}, Next: 1},
		{Kind: "action", Action: lang.Action{Kind: "recv", Payload: lang.Unit}, Next: 2},
		{Kind: "action", Action: lang.Action{Kind: "recv", Payload: lang.Bool}, Next: 3},
		{Kind: "action", Action: lang.Action{Kind: "close"}, Next: 4},
		{Kind: "action", Action: lang.Action{Kind: "release", Resource: 1}, Next: 5},
		{Kind: "action", Action: lang.Action{Kind: "release", Resource: 0}, Next: 6},
		{Kind: "return", Value: lang.Value{Type: lang.Unit}},
	})
	for _, tc := range []struct {
		name  string
		image []byte
		rows  []row
	}{
		{"branch", echo, []row{{7, 1, 5}, {5, 2, 2}, {8, 3, 3}, {9, 4, 4}, {2, 4, 4}, {4, 6, 6}, {8, 7, 7}, {9, 8, 8}, {1, 8, 8}}},
		// The saved receive decides whether the player hit the trap.
		// The clause sends the opposite answer and the caller closes.
		{"trap", lang.EncodeImage(trap.Source, trap.Graph(trapTree)), []row{
			{7, 1, 2}, {7, 6, 3}, {7, 3, 6}, {5, 4, 4}, {8, 5, 5}, {2, 5, 5}, {4, 7, 7}, {8, 8, 8}, {1, 8, 8},
		}},
		{"unit", unitImage, []row{{3, 1, 1}, {6, 2, 2}, {7, 3, 3}, {8, 4, 4}, {10, 5, 5}, {9, 6, 6}, {0, 6, 6}}},
		{"recurring", lang.EncodeImage(role.Source, role.Code), []row{{4, 1, 1}, {7, 2, 0}, {5, 3, 3}, {7, 0, 2}}},
		// Entries 0 and 4 mean empty and holding a key. A denied pickup
		// carries the key to 4. A grant always returns to 0.
		{"gate", lang.EncodeImage(gate.Source, gate.Code), []row{
			{7, 1, 5}, {7, 2, 3}, {5, 0, 0}, {4, 4, 4}, {7, 8, 11}, {7, 6, 7}, {4, 0, 0},
			{4, 0, 0}, {7, 9, 10}, {5, 0, 0}, {4, 4, 4}, {7, 12, 13}, {5, 0, 0}, {4, 4, 4},
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			image := filepath.Join(dir, "input.kir")
			write(t, dir, "input.kir", string(tc.image))
			write(t, dir, "Target.lean", endpointCertificate(t, image, tc.image))
			for _, ext := range extensions {
				t.Run(ext, func(t *testing.T) {
					output := t.TempDir()
					run(t, root, "lake", "env", "lean", "--run", filepath.Join(dir, "Target.lean"), image, filepath.Join(output, "endpoint."+ext))
					execute(t, output, ext, tc.rows)
				})
			}
		})
	}
	t.Run("delivery", func(t *testing.T) { testDelivery(t, root, extensions) })
	t.Run("gate-revision", func(t *testing.T) { testGateRevision(t, root, gate) })
	t.Run("choice", func(t *testing.T) { testChoice(t, root, extensions) })
	t.Run("linked", func(t *testing.T) { testLinked(t, root, extensions) })
	if slices.Contains(extensions, "go") {
		t.Run("pair", func(t *testing.T) { testLinkedPair(t, root) })
	}
	testUtilities(t, root, extensions)
	t.Run("resume", func(t *testing.T) { testResume(t, root, extensions) })
	if slices.Contains(extensions, "hpp") {
		t.Run("linked-cpp", func(t *testing.T) { testLinkedCPP(t, root) })
	}
	if slices.Contains(extensions, "wasm") {
		t.Run("queued-verdict", testQueuedVerdict)
		t.Run("history", testHistory)
	}
}

func testGateRevision(t *testing.T, root string, gate *lang.Role) {
	src, err := os.ReadFile(filepath.Join("..", "framed", "gate", "revised.koto"))
	if err != nil {
		t.Fatal(err)
	}
	revised, err := lang.ReadRole("revised.koto", src)
	if err != nil || revised == nil {
		t.Fatalf("revised gate: %v", err)
	}
	candidate, err := revised.WithContract(gate)
	if err != nil {
		t.Fatal(err)
	}
	// Both portable proofs export a driver theorem. Compact graphs also
	// export the proof that sharing addresses preserves each poll.
	compile := func(name string, role *lang.Role) {
		t.Helper()
		write(t, root, name+".lean", role.Certificate(role.Code, true, true))
		run(t, root, "lake", "env", "lean", "-DwarningAsError=true", "-o", name+".olean", name+".lean")
	}
	compile("GateProgram", gate.Compact())
	compile("GateRevision", candidate.Compact())
	write(t, root, "GateClient.lean", `import GateProgram
import GateRevision
#check main
#check Candidate.replay
#check (Required.conforms : Recurring.contract.Implements Recurring.spec.start.args Candidate.code)
#check driver_history
#check Candidate.driver_history
#check Sharing.certified
#check Candidate.Sharing.certified
`)
	t.Setenv("LEAN_PATH", root)
	run(t, root, "lake", "env", "lean", "-DwarningAsError=true", "GateClient.lean")
}

func installCLI(t *testing.T) {
	t.Helper()
	bin := t.TempDir()
	run(t, filepath.Join("..", ".."), "go", "build", "-o", bin, "./cmd/koto")
	t.Setenv("PATH", bin+string(os.PathListSeparator)+os.Getenv("PATH"))
	t.Setenv("TMPDIR", t.TempDir())
}

func testHistory(t *testing.T) {
	installCLI(t)
	dir := filepath.Join("..", "branching")
	out := t.TempDir()
	old, next := filepath.Join(out, "old.wasm"), filepath.Join(out, "new.wasm")
	table := filepath.Join(out, "history.json")
	run(t, dir, "koto", "compile", "-o", old, "vote.koto")
	run(t, dir, "koto", "compile", "-o", next, "vote-split.kir")
	run(t, dir, "koto", "relocate", "-history", "-o", table, "vote.koto", "vote-split.kir")
	run(t, dir, "node", "history.mjs", old, next, table)
}

func testQueuedVerdict(t *testing.T) {
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS(filepath.Join("..", "penalty-kick"))); err != nil {
		t.Fatal(err)
	}
	if err := os.Rename(filepath.Join(dir, "right.koto"), filepath.Join(dir, "away player.koto")); err != nil {
		t.Fatal(err)
	}
	// The first input decides the verdict, so exchanging the players changes the result.
	write(t, dir, "referee.koto", `session ?Bool.?Bool.!Bool.!Bool.end;
recv Bool as diveLeft; recv Bool; let goal = !diveLeft;
send goal; send goal; close; return goal;`)
	write(t, dir, "round.json", `{"format":"koto/link/1","roles":[
		{"name":"referee","source":"referee.koto","peers":["keeper",null,"striker",null]},
		{"name":"striker","source":"left.koto"},{"name":"keeper","source":"away player.koto"}]}`)
	installCLI(t)
	run(t, dir, "node", "queued-verdict.mjs")
}
