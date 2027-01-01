// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/verify"
)

func TestTraceEdit(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	write := func(name, body string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	const image = `["koto/ir/1","resource buffer a; resource buffer b; session none; release a; release b; return true;",
		[["release",0,1],["release",1,2],["return",true]]]`
	const loans = `{"requests":[{"token":1,"generation":4,"loans":["a","b"]},
		{"token":1,"generation":5,"loans":["a"]},{"token":3,"generation":4,"loans":[]}],
		"events":[{"kind":"admit","token":1,"generation":4},{"kind":"admit","token":1,"generation":5},
		{"kind":"admit","token":3,"generation":4}],"max_noncommitting":0,
		"cutover":[{"op":"host","event":0},{"op":"host","event":1},{"op":"host","event":2}]}`
	const worker = `{"entry":0,"states":[[]]}`
	const root = "../../examples/branching/"
	kir, history := write("two.kir", image), write("borrowed.json", loans)
	flat := write("straight.koto", "resource buffer a; session none; release a; return true;")
	fork := write("fork.koto", `resource buffer a; resource buffer b; session ?Bool.!Bool.!Bool.!Bool.end;
		recv Bool as x;
		if x { send true; send true; send true; release a; return (); }
		else { release a; send true; send true; send true; return (); }`)
	empty := write("empty.json", `{"requests":[],"events":[]}`)
	for _, name := range []string{"proposal.koto", "-"} {
		t.Run("proof preserves "+name, func(t *testing.T) {
			const body = "release a; return true;"
			proof := write("proposal.lean", body)
			path := filepath.Join(dir, name)
			if err := os.Symlink(proof, path); err != nil {
				t.Fatal(err)
			}
			cmd := proofCommand(t, binary, "trace", "-events", empty, "-edit", name, "-proof", proof, flat)
			cmd.Dir = dir
			var diagnostic strings.Builder
			cmd.Stderr = &diagnostic
			if out, err := cmd.Output(); err == nil || len(out) != 0 || !strings.Contains(diagnostic.String(), "would overwrite input") {
				t.Errorf("expected a collision, got %v, %d report bytes, stderr %q", err, len(out), diagnostic.String())
			}
			if after, err := os.ReadFile(path); err != nil || string(after) != body {
				t.Fatalf("saving the proof changed the proposal: %v", err)
			}
		})
	}
	t.Run("syntax error identifies the proposal", func(t *testing.T) {
		path := write("broken.koto", "return true")
		proof := write("saved.lean", "previous certificate")
		data, err := proofCommand(t, binary, "trace", "-events", empty, "-edit", path, "-proof", proof, flat).CombinedOutput()
		if err == nil || !strings.Contains(string(data), path+":1:") || strings.Contains(string(data), empty) {
			t.Fatalf("expected a source location in %s: %v\n%s", path, err, data)
		}
		if after, err := os.ReadFile(proof); err != nil || string(after) != "previous certificate" {
			t.Fatalf("malformed edit replaced the saved certificate: %v", err)
		}
	})
	for _, tc := range []struct {
		name, source, events, edit, want string
	}{
		{"saved reply", root + "echo.koto", root + "trace.json", "let same = !(!reply); return same;",
			`{"accepted":true}`},
		{"different return", root + "echo.kir", root + "trace.json", "return true;",
			`{"accepted":false,"reason":"behavior","events":[],"original":{"return":false},"proposed":{"return":true}}`},
		{"unchecked arm", root + "echo.koto", root + "trace.json", "if reply { return missing; } else { return false; }",
			`{"accepted":false,"reason":"invalid"}`},
		{"changed ownership", flat, empty, "return true;",
			`{"accepted":false,"reason":"contract","original":{"return":"Bool","owned":[],"session":null},
			  "proposed":{"return":"Bool","owned":["a"],"session":null}}`},
		// False reaches the first differing send in two polls, but must also
		// wait for two borrowers. True needs three polls and no completions.
		{"count completions", fork, history, `recv Bool as x;
			if x { send true; send true; send false; release a; return (); }
			else { release a; send false; send true; send true; return (); }`,
			`{"accepted":false,"reason":"behavior","events":[
			  {"kind":"poll","action":{"recv":"Bool"},"value":true,"progress":0,"control":"ok"},
			  {"kind":"poll","action":{"send":true},"progress":0,"control":"ok"},
			  {"kind":"poll","action":{"send":true},"progress":0,"control":"ok"}],
			  "original":{"send":true},"proposed":{"send":false}}`},
		{"two borrowers", kir, history, "release a; release b; return false;",
			`{"accepted":false,"reason":"behavior","events":[
			  {"kind":"cqe","token":1,"generation":5,"more":false},
			  {"kind":"cqe","token":1,"generation":4,"more":false},
			  {"kind":"poll","action":{"release":"a"},"progress":0,"control":"ok"},
			  {"kind":"poll","action":{"release":"b"},"progress":0,"control":"ok"}],
			  "original":{"return":true},"proposed":{"return":false}}`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := write("body.koto", tc.edit)
			proof := filepath.Join(dir, "Proposal.lean")
			args := []string{"trace", "-events", tc.events, "-edit", path, "-proof", proof}
			if tc.source == kir {
				args = append(args, "-retry-policy", write("worker.json", worker))
			}
			data, err := proofCommand(t, binary, append(args, tc.source)...).CombinedOutput()
			if err != nil {
				t.Fatalf("trace: %v\n%s", err, data)
			}
			var report struct {
				Format string
				Edit   any
				Digest string               `json:"edit_sha256"`
				Policy *struct{ Fits bool } `json:"retry_policy"`
				Proof  verify.Evidence
			}
			var want any
			if err := json.Unmarshal([]byte(tc.want), &want); err != nil {
				t.Fatal(err)
			}
			if err := json.Unmarshal(data, &report); err != nil || report.Format != "koto/execution/2" || !reflect.DeepEqual(report.Edit, want) ||
				report.Digest != verify.Digest([]byte(tc.edit)) {
				t.Fatalf("edit: %v\n%s", err, data)
			}
			cert, err := os.ReadFile(proof)
			if err != nil || verify.Digest(cert) != report.Proof.CertificateSHA256 {
				t.Fatalf("saved proof: %v", err)
			}
			if tc.source == kir {
				if report.Policy == nil || !report.Policy.Fits {
					t.Fatal("lost the simultaneous retry decision")
				}
				if _, _, err := verify.RenderEdit(t.Context(), string(cert), []byte(image), []byte(tc.edit+" "), []byte(worker)); err == nil ||
					!strings.Contains(err.Error(), "source file differs") {
					t.Fatalf("changed continuation: %v", err)
				}
				other := strings.Replace(image, `["return",true]`, `["return",false]`, 1)
				if _, _, err := verify.RenderEdit(t.Context(), string(cert), []byte(other), []byte(tc.edit), []byte(worker)); err == nil ||
					!strings.Contains(err.Error(), "IR image differs") {
					t.Fatalf("changed image: %v", err)
				}
			}
		})
	}
}
