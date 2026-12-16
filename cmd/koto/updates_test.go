// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func TestProtocolUpdates(t *testing.T) {
	bin := cliBinary(t)
	dir := t.TempDir()
	proof := filepath.Join(dir, "Updates.lean")
	input := []byte("protocol Echo { resource buffer b; recv Bool as x; send x; release b; close; return x; }")
	// A progress event and a worker move keep the original loan. The two
	// turns have different earlier sends and exactly the same physical cut.
	events := []byte(`{"requests":[{"token":4,"generation":3,"loans":["b"]}],"events":[
		{"kind":"admit","token":4,"generation":3},
		{"kind":"poll","worker":0,"control":"ok","progress":1,"value":0},
		{"kind":"poll","worker":0,"control":"ok","progress":1,"value":0},
		{"kind":"cqe","token":4,"generation":3,"more":true},
		{"kind":"move","worker":0,"owner":0}]}`)
	spec := []byte(`{"format":"koto/updates/1","tags":2,"turns":[
		{"inputs":[0],"kept":0},{"inputs":[1],"kept":0}],
		"requests":[{"token":4,"generation":3,"symbols":2}]}`)
	path, policy := filepath.Join(dir, "history.json"), filepath.Join(dir, "updates.json")
	if err := os.WriteFile(path, events, 0600); err != nil {
		t.Fatal(err)
	}
	run := func(data []byte, feasible bool) string {
		t.Helper()
		if err := os.WriteFile(policy, data, 0600); err != nil {
			t.Fatal(err)
		}
		cmd := proofCommand(t, bin, "trace", "-events", path, "-updates", policy, "-proof", proof, "-")
		cmd.Stdin = bytes.NewReader(input)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("trace: %v\n%s", err, out)
		}
		cert, err := os.ReadFile(proof)
		if err != nil {
			t.Fatal(err)
		}
		var report struct {
			Format   string
			Source   string `json:"source_sha256"`
			Spec     string `json:"updates_sha256"`
			Returned *uint32
			Live     []trace.Key `json:"live_requests"`
			Proof    verify.Evidence
			Updates  struct {
				Feasible    *bool
				Needed      []trace.Key
				Full, Cells []int
				Columns     []struct {
					Rank           int
					Before, Packet []int
				}
			}
		}
		if err := json.Unmarshal(out, &report); err != nil || report.Format != "koto/protocol-trace/1" || report.Spec != verify.Digest(data) ||
			report.Source != verify.Digest(input) || report.Proof.CertificateSHA256 != verify.Digest(cert) {
			t.Fatalf("wrong proof identity: %v\n%s", err, out)
		}
		if report.Returned != nil || len(report.Live) != 1 || report.Live[0] != (trace.Key{Token: 4, Generation: 3}) {
			t.Fatalf("wrong pending request: %s", out)
		}
		u := report.Updates
		if u.Feasible == nil || *u.Feasible != feasible || len(u.Needed) != 1 ||
			u.Needed[0] != (trace.Key{Token: 4, Generation: 3}) {
			t.Fatalf("wrong coverage or feasibility: %s", out)
		}
		if feasible {
			if len(u.Columns) != 1 || u.Columns[0].Rank != 1 || len(u.Cells) != 1 || u.Cells[0] != 0 ||
				len(u.Full) != 2 || u.Full[0] == u.Full[1] || len(u.Columns[0].Before) != 2 ||
				u.Columns[0].Before[0] != u.Columns[0].Before[1] || len(u.Columns[0].Packet) != 2 ||
				u.Columns[0].Packet[0] == u.Columns[0].Packet[1] {
				t.Fatalf("wrong update tables: %s", out)
			}
		} else if len(u.Columns) != 0 {
			t.Fatalf("returned a table for an infeasible request: %s", out)
		}
		return string(cert)
	}
	cert := run(spec, true)
	tight := bytes.Replace(spec, []byte(`"tags":2`), []byte(`"tags":1`), 1)
	run(tight, false)
	reject := func(certificate, want string) {
		t.Helper()
		if _, _, err := verify.RenderUpdates(t.Context(), certificate, input, events, tight); err == nil ||
			!strings.Contains(err.Error(), want) {
			t.Fatalf("want %q, got %v", want, err)
		}
	}
	reject(cert, "update specification bytes differ")
	embed := func(data []byte) string {
		var b strings.Builder
		lang.WriteSourceBytes(&b, string(data))
		return b.String()
	}
	reject(strings.Replace(cert, embed(spec), embed(tight), 1), "update specification differs")
}
