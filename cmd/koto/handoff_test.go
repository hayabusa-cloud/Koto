// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

// The clock has no live borrower yet. Even without a grant, a worker
// that can inspect the scoreboard can distinguish the two ready bits.
func TestHandoffVisibility(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	write := func(name string, data []byte) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	src, err := os.ReadFile("../../examples/ports/testdata/score.koto")
	if err != nil {
		t.Fatal(err)
	}
	p, err := lang.ReadProtocol("score.koto", src)
	if err != nil {
		t.Fatal(err)
	}
	write("score.kir", p.Image())
	write("log.json", []byte(`{"events":[{"kind":"poll","worker":0,"control":"ok","progress":1,"value":0}]}`))
	for _, tc := range []struct {
		visible bool
		pending string
	}{{true, ""}, {false, ""}, {true, `,"pending":[{"turn":[[0]],"symbol":4294967295}]`}} {
		port := `{"source":"images/../score.kir","events":"events/../log.json","target":[]`
		if tc.visible {
			// An empty grant still reveals a label, including with Go's field spelling.
			port += `,"Stored":[]`
		}
		data := []byte(`{"format":"koto/handoff/1","ports":[` + port + `}],"turns":[[[0]],[[1]]]` + tc.pending + `}`)
		path := write("handoff.json", data)
		proof := filepath.Join(dir, "Worker.lean")
		out, err := proofCommand(t, binary, "handoff", "-proof", proof, path).CombinedOutput()
		if err != nil {
			t.Fatalf("%v\n%s", err, out)
		}
		var result struct {
			Manifest string          `json:"manifest_sha256"`
			Total    json.RawMessage `json:"extension_total"`
			Proof    verify.Evidence
			Plan     struct {
				Feasible  bool
				Symbols   uint64
				Least     bool
				Collision []int
				Send      []json.RawMessage
				Receive   []json.RawMessage
			}
		}
		if err := json.Unmarshal(out, &result); err != nil {
			t.Fatal(err)
		}
		if result.Total != nil {
			t.Fatal("unexpected extension_total without a report change")
		}
		cert, err := os.ReadFile(proof)
		if err != nil || result.Manifest != verify.Digest(data) || result.Proof.CertificateSHA256 != verify.Digest(cert) {
			t.Fatal("wrong proof or manifest identity", err)
		}
		r := result.Plan
		if tc.pending != "" {
			// Only one old number needs a decoder entry, even at the limit.
			if !r.Feasible || r.Symbols != 1<<32 || !r.Least || len(r.Send) != 2 || len(r.Receive) != 3 {
				t.Fatalf("sparse old symbol: %s", out)
			}
			changed := strings.Replace(string(data), "4294967295", "1", 1)
			write("handoff.json", []byte(changed))
			reject := func(certificate, want string) {
				t.Helper()
				if _, _, err := verify.RenderHandoff(t.Context(), certificate, path); err == nil ||
					!strings.Contains(err.Error(), want) {
					t.Fatalf("want %q, got %v", want, err)
				}
			}
			reject(string(cert), "handoff manifest bytes differ")
			embed := func(text string) string {
				var b strings.Builder
				lang.WriteSourceBytes(&b, text)
				return b.String()
			}
			reject(strings.Replace(string(cert), embed(string(data)), embed(changed), 1), "handoff manifest differs")
		} else if tc.visible {
			if !r.Feasible || r.Symbols != 2 || !r.Least || len(r.Send) != 2 || len(r.Receive) != 2 || r.Collision != nil {
				t.Fatalf("empty grant: %s", out)
			}
		} else if r.Feasible || !slices.Equal(r.Collision, []int{0, 1}) || r.Send != nil || r.Receive != nil {
			t.Fatalf("no access: %s", out)
		}
	}

	// A history named "-" in a manifest is a file, even in the current directory.
	write("handoff.json", []byte(`{"format":"koto/handoff/1","ports":[{"source":"score.kir","events":"-","target":[]}],"turns":[[[0]],[[1]]]}`))
	if err := os.Rename(filepath.Join(dir, "log.json"), filepath.Join(dir, "history.lean")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("history.lean", filepath.Join(dir, "-")); err != nil {
		t.Fatal(err)
	}
	cmd := proofCommand(t, binary, "handoff", "-proof", "history.lean", "handoff.json")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(out), "would overwrite input") {
		t.Fatalf("proof aliases history: %v\n%s", err, out)
	}
}

func checkTraffic(t *testing.T, spec, testFile string) (string, []byte, []byte) {
	t.Helper()
	dir := t.TempDir()
	for _, name := range []string{"score.koto", "score-events.json"} {
		src, err := os.ReadFile("../../examples/ports/testdata/" + name)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), src, 0600); err != nil {
			t.Fatal(err)
		}
	}
	path, proof := filepath.Join(dir, "handoff.json"), filepath.Join(dir, "Traffic.lean")
	if err := os.WriteFile(path, []byte(spec), 0600); err != nil {
		t.Fatal(err)
	}
	target := filepath.Join(dir, "monitor.go")
	out, err := proofCommand(t, cliBinary(t), "handoff", "-proof", proof, "-monitor", target, path).CombinedOutput()
	if err != nil {
		t.Fatalf("traffic: %v\n%s", err, out)
	}
	var result struct {
		Monitor string `json:"monitor_sha256"`
	}
	if err := json.Unmarshal(out, &result); err != nil {
		t.Fatal(err)
	}
	cert, err := os.ReadFile(proof)
	if err != nil {
		t.Fatal(err)
	}
	code, err := os.ReadFile(target)
	if err != nil || verify.Digest(code) != result.Monitor {
		t.Fatal("wrong monitor identity", err)
	}
	if err := os.CopyFS(dir, os.DirFS("testdata")); err != nil {
		t.Fatal(err)
	}
	test := exec.CommandContext(t.Context(), "go", "test", "-count=1", "monitor.go", testFile)
	test.Dir = dir
	if output, err := test.CombinedOutput(); err != nil {
		t.Fatalf("generated monitor: %v\n%s", err, output)
	}
	return path, cert, out
}

func TestHandoffTotality(t *testing.T) {
	const header = `{"format":"koto/handoff/1","ports":[{"source":"score.koto","events":"score-events.json","stored":[],"target":[]}],
 "turns":[[[5]]],"traffic":{"messages":[{"turn":[[5]],"symbol":2},{"turn":[[4]],"symbol":3},
 {"turn":[[5]],"symbol":4},{"turn":[[4]],"symbol":4}],`
	for _, tc := range []struct {
		name, traffic, total, test string
	}{
		{"balance", `"reports":[[0]],"additional_reports":[[0,1,2],[1]],"events":[{"send":0},{"send":2}]}}`,
			"true", "balance_test.go"},
		{"groups", `"reports":[[2,3],[0,1]],"additional_reports":[[1]],"events":[{"send":0},{"send":1},{"send":0},{"retire":[0,1]}]}}`,
			"false", "crossing_test.go"},
		{"overlap", `"reports":[[0],[0,1]],"additional_reports":[[1]],"events":[{"send":0},{"send":1},{"send":0},{"retire":[0,1]}]}}`,
			"false", "crossing_test.go"},
		{"connected", `"reports":[[0,1],[1,2],[0,2]],"additional_reports":[[2]],"events":[{"send":0},{"send":1},{"retire":[0,1]},{"send":2}]}}`,
			"false", "survivor_test.go"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, _, out := checkTraffic(t, header+tc.traffic, tc.test)
			var result struct {
				Total json.RawMessage `json:"extension_total"`
			}
			if err := json.Unmarshal(out, &result); err != nil || string(result.Total) != tc.total {
				t.Fatalf("want extension_total=%s: %v\n%s", tc.total, err, out)
			}
		})
	}
}

func TestHandoffPacking(t *testing.T) {
	const spec = `{"format":"koto/handoff/1","ports":[{"source":"score.koto","events":"score-events.json","stored":[],"target":[]}],
 "turns":[[[5]]],"traffic":{"messages":[{"turn":[[5]],"symbol":2},{"turn":[[4]],"symbol":3},
 {"turn":[[5]],"symbol":4},{"turn":[[4]],"symbol":4}],
 "reports":[[1,2,3],[0,1,3],[2,3],[0,2,3],[0,1,2]],"additional_reports":[[3]],
 "events":[{"send":0},{"send":1},{"send":1},{"send":2},{"send":3}]}}`
	checkTraffic(t, spec, "packing_test.go")
}

func TestHandoffTraffic(t *testing.T) {
	const spec = `{"format":"koto/handoff/1","ports":[{"source":"score.koto","events":"score-events.json","stored":[],"target":[]}],
 "turns":[[[5]]],"traffic":{"messages":[{"turn":[[5]],"symbol":2},{"turn":[[4]],"symbol":3},{"turn":[[5]],"symbol":4},
 {"turn":[[4]],"symbol":3},{"turn":[[4]],"symbol":4}],
 "reports":[[1,0],[1,2],[0],[1],[2],[3,4]],"additional_reports":[[3],[4],[0,3]],"events":[{"send":0},{"send":1},{"send":2},{"retire":[0,1]},{"retire":[1,2]}]}}`
	path, cert, out := checkTraffic(t, spec, "monitor_test.go")
	var result struct {
		Plan struct {
			Pending []int `json:"pending_indices"`
			Symbols int
		}
	}
	if err := json.Unmarshal(out, &result); err != nil || !slices.Equal(result.Plan.Pending, []int{0, 1, 2}) || result.Plan.Symbols != 5 {
		t.Fatalf("singleton survivor with three possibilities: %v\n%s", err, out)
	}
	// Adding the root as a summand would count the removed class and
	// reuse the same occurrences twice, even with a correct pairing.
	broken := strings.Replace(string(cert), "⟨[1],[[", "⟨[1],[[0, ", 1)
	if broken == string(cert) {
		t.Fatal("missing split at bridge")
	}
	if _, _, err := verify.RenderHandoff(t.Context(), broken, path); err == nil || !strings.Contains(err.Error(), "acceptsTraffic") || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("bad monitor dependency: %v", err)
	}
	// The bridge must account for every class in the new root.
	head, change, ok := strings.Cut(string(cert), "def change : Receipts.Extension := ")
	if !ok {
		t.Fatal("missing report extension")
	}
	wrong := strings.Replace(change, "[[[0, 1, 2, 3, 4]]", "[[[0, 1, 2, 3]]", 1)
	if wrong == change {
		t.Fatal("missing root in conversion")
	}
	if _, _, err := verify.RenderHandoff(t.Context(), head+"def change : Receipts.Extension := "+wrong, path); err == nil ||
		!strings.Contains(err.Error(), "change.checked") || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("incomplete conversion: %v", err)
	}
	// Reversing this order preserves the matching but misses the last
	// reachable send. Changing a pinned number preserves the matching too.
	for _, tc := range []struct{ from, to string }{
		{"[(4,1), (3,0)]", "[(3,0), (4,1)]"},
		{"[2, 3, 4],by decide", "[2, 3, 5],by decide"},
	} {
		modified := strings.Replace(string(cert), tc.from, tc.to, 1)
		if modified == string(cert) {
			t.Fatalf("missing %q", tc.from)
		}
		if _, _, err := verify.RenderHandoff(t.Context(), modified, path); err == nil || !strings.Contains(err.Error(), "decide") || !strings.Contains(err.Error(), "Transfer.certified") {
			t.Fatalf("expected the traffic proof to reject %q: %v", tc.to, err)
		}
	}
}
