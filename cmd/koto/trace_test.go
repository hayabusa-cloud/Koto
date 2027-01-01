// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func TestTraceExecution(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	source := []byte("resource buffer payload; session !Bool.end; send true; return ();")
	events := []byte(`{"requests":[{"token":7,"generation":1,"loans":["payload"]}],"max_noncommitting":1,"events":[{"kind":"admit","token":7,"generation":1},{"kind":"poll","progress":9,"control":"errMore"},{"kind":"poll","progress":1,"control":"ok"}]}`)
	for name, data := range map[string][]byte{"source.koto": source, "trace.json": events} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	args := []string{"trace", "-events", filepath.Join(dir, "trace.json"), filepath.Join(dir, "source.koto")}
	cmd := proofCommand(t, binary, args...)
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("trace: %v\n%s", err, output)
	}
	var record struct {
		Format       string
		SourceSHA256 string `json:"source_sha256"`
		TraceSHA256  string `json:"trace_sha256"`
		Proof        verify.Evidence
		Execution    trace.Result
		Assumptions  []string
	}
	if err := json.Unmarshal(output, &record); err != nil {
		t.Fatal(err)
	}
	if record.Format != "koto/execution/1" || !record.Execution.SourceDone || record.Execution.RequestsDrained || record.Execution.Position != 1 || len(record.Execution.Live) != 1 || len(record.Assumptions) == 0 || record.Proof.InputsSHA256 == "" || record.Proof.CertificateSHA256 == "" {
		t.Fatalf("missing checked residual or evidence: %s", output)
	}
	if record.SourceSHA256 != verify.Digest(source) || record.TraceSHA256 != verify.Digest(events) {
		t.Fatal("input hashes differ")
	}
	if bytes.Contains(output, []byte(`"retry_policy"`)) {
		t.Fatal("a trace without a proposal reported a retry verdict")
	}
	budget := record.Execution.Budget
	if record.Execution.Polls != 2 || record.Execution.Noncommitting != 1 || budget == nil || budget.RemainingCredit != 1 || budget.AttemptBound != "2" || budget.RemainingAttemptBound != "0" {
		t.Fatalf("missing checked poll budget: %s", output)
	}
	for name, before := range map[string][]byte{"source.koto": source, "trace.json": events} {
		after, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil || !bytes.Equal(before, after) {
			t.Fatalf("trace rewrote %s", name)
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "trace.json"), bytes.Replace(events, []byte(`"max_noncommitting":1`), []byte(`"max_noncommitting":0`), 1), 0600); err != nil {
		t.Fatal(err)
	}
	cmd = proofCommand(t, binary, args...)
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	if err := cmd.Run(); err == nil || stdout.Len() != 0 || !strings.Contains(stderr.String(), "exceeds max_noncommitting 0") {
		t.Fatalf("invalid budget must fail without a success report: %v; stdout=%s stderr=%s", err, &stdout, &stderr)
	}
	cmd = exec.CommandContext(t.Context(), binary, "trace", filepath.Join(dir, "source.koto"))
	if output, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(output), "trace requires -events") {
		t.Fatalf("missing trace path: %v\n%s", err, output)
	}
}

func TestRoleTraceReplay(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	proof := filepath.Join(dir, "Round.lean")
	path := filepath.Join(dir, "events.json")
	source, err := os.ReadFile("../../examples/execution/round.koto")
	if err != nil {
		t.Fatal(err)
	}
	role, err := lang.ReadRole("round.koto", source)
	if err != nil || role == nil {
		t.Fatalf("role: %v", err)
	}
	image := lang.EncodeImage(string(source), role.Code)
	// The true bit belongs to an unfinished receive. The committed false
	// bit closes the session. Both notices have been copied but the host
	// has delivered only the intermediate completion.
	history := []byte(`{"requests":[{"token":7,"generation":1,"loans":["banner"]}],
		"captures":[{"after":1,"notices":[{"token":7,"more":true},{"token":7,"more":false}]}],
		"events":[
		{"kind":"admit","token":7,"generation":1},
		{"kind":"poll","progress":1,"control":"ok"},
		{"kind":"poll","progress":0,"control":"wouldBlock","value":true},
		{"kind":"poll","progress":0,"control":"ok","value":false},
		{"kind":"poll","progress":0,"control":"ok"},
		{"kind":"cqe","capture":0}]}`)
	if err := os.WriteFile(path, history, 0600); err != nil {
		t.Fatal(err)
	}
	cmd := proofCommand(t, binary, "trace", "-proof", proof, "-events", path, "-")
	cmd.Stdin = bytes.NewReader(image)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("trace: %v\n%s", err, out)
	}
	cert, err := os.ReadFile(proof)
	if err != nil {
		t.Fatal(err)
	}
	var report struct {
		Format    string
		Source    string `json:"source_sha256"`
		History   string `json:"trace_sha256"`
		Execution trace.RoleResult
		Proof     verify.Evidence
	}
	if err := json.Unmarshal(out, &report); err != nil || report.Format != "koto/role-trace/1" ||
		report.Source != verify.Digest(image) || report.History != verify.Digest(history) ||
		report.Proof.CertificateSHA256 != verify.Digest(cert) {
		t.Fatalf("wrong trace identity: %v\n%s", err, out)
	}
	c := report.Execution.Captures
	if report.Execution.Next != 9 || len(report.Execution.BlockedBy) != 1 || c == nil ||
		c.NextRelease == nil || c.NextRelease.Resource != "banner" || !reflect.DeepEqual(c.NextRelease.Terminals, []int{1}) {
		t.Fatalf("missing terminal demand: %s", out)
	}

	// Alter both copies of the recording, leaving the typed events alone.
	// The source path and the ledger are insensitive to the progress count.
	changed := bytes.Replace(history, []byte(`"progress":1`), []byte(`"progress":2`), 1)
	altered := strings.Replace(string(cert), embedTrace(history), embedTrace(changed), 1)
	if _, err := verify.CheckImageSource(t.Context(), altered, image, changed); err == nil || !strings.Contains(err.Error(), "poll differs") {
		t.Fatalf("expected a mismatched poll, got %v", err)
	}
}

func TestLoanInferenceReplay(t *testing.T) {
	const source = "../../examples/execution/round.koto"
	const history = "../../examples/execution/busy.json"
	proof := filepath.Join(t.TempDir(), "Busy.lean")
	out, err := proofCommand(t, cliBinary(t), "trace", "-proof", proof, "-events", history, source).CombinedOutput()
	if err != nil {
		t.Fatalf("trace: %v\n%s", err, out)
	}
	var report struct{ Execution trace.RoleResult }
	if err := json.Unmarshal(out, &report); err != nil {
		t.Fatal(err)
	}
	inventory := report.Execution.Inventory
	if inventory == nil || !reflect.DeepEqual(inventory.Rows, []trace.LoanRow{
		{Token: 7, Generation: 1, Possible: []string{"banner"}, Required: []string{"banner"}},
		{Token: 8, Generation: 1, Possible: []string{"banner"}, Required: []string{}},
	}) || !reflect.DeepEqual(report.Execution.BlockedBy, []trace.Key{{Token: 7, Generation: 1}}) {
		t.Fatalf("wrong attribution or blockers: %s", out)
	}
	cert, err := os.ReadFile(proof)
	if err != nil || !bytes.Contains(cert, []byte("theorem clearance")) || !bytes.Contains(cert, []byte("theorem borrower")) {
		t.Fatalf("missing inference proof: %v", err)
	}
	data, err := os.ReadFile(history)
	if err != nil {
		t.Fatal(err)
	}
	endpoint, err := os.ReadFile(source)
	if err != nil {
		t.Fatal(err)
	}
	// Change both byte strings so only the independent reader can catch
	// the mismatch between the measurement and the theorem.
	changed := bytes.Replace(data, []byte(`["banner"]`), []byte("[]"), 1)
	altered := strings.Replace(string(cert), embedTrace(data), embedTrace(changed), 1)
	if _, err := verify.CheckImageSource(t.Context(), altered, endpoint, changed); err == nil || !strings.Contains(err.Error(), "busy readings differ") {
		t.Fatalf("altered provider reading: %v", err)
	}
}

func TestIndependentRoleReplay(t *testing.T) {
	const source = "../../examples/execution/round.koto"
	const path = "../../examples/execution/independent.json"
	proof := filepath.Join(t.TempDir(), "History.lean")
	out, err := proofCommand(t, cliBinary(t), "trace", "-proof", proof, "-events", path, source).CombinedOutput()
	if err != nil {
		t.Fatalf("trace: %v\n%s", err, out)
	}
	cert, err := os.ReadFile(proof)
	if err != nil || !bytes.Contains(cert, []byte("theorem any_order")) || !bytes.Contains(out, []byte(`"service_span": 5`)) {
		t.Fatalf("missing independent replay or service bound: %v\n%s", err, out)
	}
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	endpoint, err := os.ReadFile(source)
	if err != nil {
		t.Fatal(err)
	}
	// Substituting both copies bypasses a byte comparison. The independent
	// reader must still compare each projection against the proof events.
	for _, tc := range []struct{ from, to, want string }{
		{`"resource": "banner"`, `"resource": "unknown"`, "owner release differs"},
		{`"more": true`, `"more": false`, "owner event differs"},
		{`"progress": 1`, `"progress": 0`, "poll differs"},
	} {
		changed := bytes.Replace(data, []byte(tc.from), []byte(tc.to), 1)
		altered := strings.Replace(string(cert), embedTrace(data), embedTrace(changed), 1)
		if _, err := verify.CheckImageSource(t.Context(), altered, endpoint, changed); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("expected %q after changing %s, got %v", tc.want, tc.from, err)
		}
	}
}

func TestFrameSlotReplay(t *testing.T) {
	binary := cliBinary(t)
	const source = "../../examples/execution/round.koto"
	const path = "../../examples/execution/frame.json"
	proof := filepath.Join(t.TempDir(), "Frame.lean")
	out, err := proofCommand(t, binary, "trace", "-proof", proof, "-events", path, source).CombinedOutput()
	if err != nil {
		t.Fatalf("trace: %v\n%s", err, out)
	}
	cert, err := os.ReadFile(proof)
	if err != nil || !bytes.Contains(cert, []byte("theorem stillBorrowed")) || !bytes.Contains(cert, []byte("theorem physical_release")) {
		t.Fatalf("no proof of the outstanding frame: %v", err)
	}
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	endpoint, err := os.ReadFile(source)
	if err != nil {
		t.Fatal(err)
	}
	// Changing both copies of the JSON must still fail against the
	// separate arithmetic evidence and poll sequence.
	changed := bytes.Replace(data, []byte("0, 0]"), []byte("0, 2]"), 1)
	altered := strings.Replace(string(cert), embedTrace(data), embedTrace(changed), 1)
	if _, err := verify.CheckImageSource(t.Context(), altered, endpoint, changed); err == nil || !strings.Contains(err.Error(), "provider samples differ") {
		t.Fatalf("expected independent provider replay to reject the altered count: %v", err)
	}
}

func embedTrace(data []byte) string {
	var b strings.Builder
	lang.WriteSourceBytes(&b, string(data))
	return b.String()
}

func TestPortTraceReplay(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	proof := filepath.Join(dir, "Trace.lean")
	path := filepath.Join(dir, "events.json")
	source := []byte("protocol Ack { recv Bool as x; close; return (); }")
	p, err := lang.ReadProtocol("-", source)
	if err != nil {
		t.Fatal(err)
	}
	image := p.Image()
	// Exercise Go's field matching, including the two non-ASCII characters
	// that fold to letters in these field names.
	history := []byte(`{"Max_noncommitting":1,"event\u017f":[
		{"\u212aind":"poll","worker":0,"progress":0,"control":"wouldBlock"},
		{"kind":"poll","worker":0,"progress":1,"control":"ok","value":1},
		{"kind":"poll","worker":0,"progress":0,"control":"ok"}]}`)
	if err := os.WriteFile(path, history, 0600); err != nil {
		t.Fatal(err)
	}
	cmd := proofCommand(t, binary, "trace", "-proof", proof, "-events", path, "-")
	cmd.Stdin = bytes.NewReader(image)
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
		Trace    string `json:"trace_sha256"`
		Returned *uint32
		Minimum  *uint64 `json:"minimum_events"`
		Proof    verify.Evidence
	}
	if err := json.Unmarshal(out, &report); err != nil || report.Format != "koto/protocol-trace/1" || report.Source != verify.Digest(image) ||
		report.Trace != verify.Digest(history) || report.Proof.CertificateSHA256 != verify.Digest(cert) {
		t.Fatalf("wrong trace identity: %v\n%s", err, out)
	}
	if report.Returned == nil || *report.Returned != 0 {
		t.Fatalf("missing zero return rank: %s", out)
	}
	if report.Minimum == nil || *report.Minimum != 0 {
		t.Fatalf("expected zero remaining events at return: %s", out)
	}

	reject := func(proof string, input, events []byte, want string) {
		t.Helper()
		if _, err := verify.CheckImageSource(t.Context(), proof, input, events); err == nil || !strings.Contains(err.Error(), want) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
	reject(strings.Replace(string(cert), "def requiredEvents : Nat := 0", "def requiredEvents : Nat := 1", 1), image, history, "Progress.work finalState")

	// Same endpoint and cursor, different files.
	reject(string(cert), source, history, "protocol input bytes differ")
	more := bytes.Replace(history, []byte(`0,"control":"wouldBlock"`), []byte(`1,"control":"errMore"`), 1)
	reject(string(cert), image, more, "protocol history bytes differ")

	// Change both copies of the history. The reader must still compare
	// the reported rank and retry allowance with the checked run.
	for _, tc := range []struct{ field, want string }{
		{"value", "poll differs"},
		{"Max_noncommitting", "protocol retry allowance differs"},
	} {
		changed := bytes.Replace(history, []byte(tc.field+`":1`), []byte(tc.field+`":0`), 1)
		reject(strings.Replace(string(cert), embedTrace(history), embedTrace(changed), 1), image, changed, tc.want)
	}
}

func TestRetryPolicyAtCut(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	write := func(name, data string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	const image = `["koto/ir/1","resource buffer payload; session !Bool.end; send true; return ();",
		[["send",true,1],["return",null]]]`
	const returned = `{"requests":[{"token":7,"generation":1,"loans":["payload"]}],"max_noncommitting":0,
		"events":[{"kind":"admit","token":7,"generation":1},{"kind":"poll","progress":1,"control":"ok"}],
		"cutover":[{"op":"host","event":0},{"op":"poll","ticket":0,"event":1}]}`
	root := "../../examples/execution/"
	flat, cut := root+"release.koto", root+"retry-cut.json"
	kir, done := write("role.kir", image), write("returned.json", returned)
	full := write("full.json", `{"max_noncommitting":18446744073709551615,"requests":[],"events":[],"cutover":[{"op":"take"}]}`)
	type explanation struct {
		Path, Prefix, Cycle [][2]int
		Repetitions         string
	}
	const rows = `[[[1,1]],[[0,1]],[[1,2]]]`
	large := strings.TrimSuffix(rows, "]") + strings.Repeat(",[]", 253) + "]"
	for _, tc := range []struct {
		name, source, events, entry, states, maximum string
		fits                                         bool
		witness                                      *explanation
	}{
		{"finite excess", flat, cut, "0", rows, "1", false, &explanation{Path: [][2]int{{1, 1}}}},
		{"silent transfers in a 256-state policy", flat, cut, "1", large, "0", true, nil},
		{"unbounded entry", flat, cut, "2", rows, "null", false, &explanation{Prefix: [][2]int{}, Cycle: [][2]int{{1, 2}}, Repetitions: "1"}},
		{"prefix already exceeds credit", flat, cut, "0", `[[[1,1]],[[1,2]],[[1,3]],[[1,2]]]`, "null", false,
			&explanation{Prefix: [][2]int{{1, 1}, {1, 2}}, Cycle: [][2]int{{1, 3}, {1, 2}}, Repetitions: "0"}},
		{"returned with a live loan", kir, done, "2", rows, "0", true, nil},
		{"cycle beyond uint64", kir, full, "0", `[[[0,1]],[[0,1],[1,2]],[[0,1]]]`, "null", false,
			&explanation{Prefix: [][2]int{{0, 1}}, Cycle: [][2]int{{1, 2}, {0, 1}}, Repetitions: "18446744073709551616"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			candidate := `{"entry":` + tc.entry + `,"states":` + tc.states + `}`
			policy, proof := write("worker.json", candidate), filepath.Join(dir, "Cut.lean")
			out, err := proofCommand(t, binary, "trace", "-events", tc.events, "-retry-policy", policy, "-proof", proof, tc.source).CombinedOutput()
			if err != nil {
				t.Fatalf("check proposed entry: %v\n%s", err, out)
			}
			var report struct {
				PolicyHash string `json:"retry_policy_sha256"`
				TraceHash  string `json:"trace_sha256"`
				Decision   struct {
					Entry   json.RawMessage `json:"entry"`
					Maximum json.RawMessage `json:"max_additional_waits"`
					Fits    *bool           `json:"fits"`
					Witness *explanation    `json:"counterexample"`
				} `json:"retry_policy"`
				Proof     verify.Evidence
				Execution trace.Result
			}
			events, err := os.ReadFile(tc.events)
			if err != nil {
				t.Fatal(err)
			}
			if err := json.Unmarshal(out, &report); err != nil || report.PolicyHash != verify.Digest([]byte(candidate)) ||
				report.TraceHash != verify.Digest(events) || string(report.Decision.Entry) != tc.entry ||
				string(report.Decision.Maximum) != tc.maximum || report.Decision.Fits == nil || *report.Decision.Fits != tc.fits ||
				!reflect.DeepEqual(report.Decision.Witness, tc.witness) {
				t.Fatalf("incorrect policy or capture: %v\n%s", err, out)
			}
			cert, err := os.ReadFile(proof)
			if err != nil || verify.Digest(cert) != report.Proof.CertificateSHA256 {
				t.Fatalf("saved certificate differs from reported proof: %v", err)
			}
			if tc.events == full {
				silent := strings.Replace(string(cert), ".cycle [(0,1)] [(1,2), (0,1)]", ".cycle [(0,1)] [(0,1)]", 1)
				if _, _, err := verify.RenderRetryPolicy(t.Context(), silent, []byte(image), []byte(candidate)); err == nil {
					t.Fatal("a silent cycle passed as an unbounded counterexample")
				}
				missing := strings.Replace(string(cert), "(some counterexample) args", "none args", 1)
				if _, _, err := verify.RenderRetryPolicy(t.Context(), missing, []byte(image), []byte(candidate)); err == nil ||
					!strings.Contains(err.Error(), "missing retry counterexample") {
					t.Fatalf("an unexplained rejection passed replay: %v", err)
				}
			}
			if tc.events == done {
				if !report.Execution.SourceDone || report.Execution.RequestsDrained {
					t.Fatal("expected a returned source with a live borrower")
				}
				other := strings.Replace(candidate, "[1,1]", "[0,1]", 1)
				if _, _, err := verify.RenderRetryPolicy(t.Context(), string(cert), []byte(image), []byte(other)); err == nil ||
					!strings.Contains(err.Error(), "proved entry or transitions") {
					t.Fatalf("substituted graph with the same verdict: %v", err)
				}
				otherImage := strings.Replace(image, "send true;", "send  true;", 1)
				if _, _, err := verify.RenderRetryPolicy(t.Context(), string(cert), []byte(otherImage), []byte(candidate)); err == nil ||
					!strings.Contains(err.Error(), "proved source or control graph") {
					t.Fatalf("substituted endpoint with the same verdict: %v", err)
				}
			}
		})
	}
}

func TestTraceInputDiagnostics(t *testing.T) {
	binary := buildCLI(t)
	const execution = "../../examples/execution/"
	const ports = "../../examples/ports/testdata/"
	for _, tc := range []struct {
		name, source, events, flag, data, want string
		historyError                           bool
	}{
		{"cost", execution + "release.koto", execution + "retry-cut.json", "-retry-policy",
			`{"entry":0,"states":[[[2,0]]]}`, "cost 0 or 1", false},
		{"target", execution + "release.koto", execution + "retry-cut.json", "-retry-policy",
			`{"entry":0,"states":[[[1,null]]]}`, "/states/0/0/1", false},
		{"admission", execution + "release.koto", execution + "permissions.json", "-admission",
			`{"resource":"payload","routes":[{"class":"read","all":[null]}]}`, "/routes/0/all/0", false},
		{"resource", execution + "release.koto", execution + "permissions.json", "-admission",
			`{"resource":"other","routes":[]}`, `unknown source resource "other"`, false},
		{"updates", ports + "score.koto", ports + "score-events.json", "-updates",
			`{"format":"koto/updates/1","tags":1,"turns":[{"inputs":[600],"kept":0}],"requests":[]}`, "rank 600 outside receive 0 range [0,6)", false},
		{"empty updates", ports + "score.koto", ports + "score-events.json", "-updates",
			"", "empty update specification", false},
		{"missing cutover", execution + "release.koto", execution + "release.json", "-retry-policy",
			`{"entry":0,"states":[[]]}`, "requires cutover", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			input, proof := filepath.Join(dir, "input.json"), filepath.Join(dir, "previous.lean")
			if err := os.WriteFile(input, []byte(tc.data), 0600); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(proof, []byte("previous certificate"), 0600); err != nil {
				t.Fatal(err)
			}
			cmd := exec.CommandContext(t.Context(), binary, "trace", "-events", tc.events, tc.flag, input, "-proof", proof, tc.source)
			var stdout, stderr bytes.Buffer
			cmd.Stdout, cmd.Stderr = &stdout, &stderr
			want, other := input, tc.events
			if tc.historyError {
				want, other = other, want
			}
			err := cmd.Run()
			if err == nil || stdout.Len() != 0 || !strings.Contains(stderr.String(), tc.want) ||
				!strings.Contains(stderr.String(), want) || strings.Contains(stderr.String(), other) {
				t.Fatalf("want %q in %s: %v, stdout=%s stderr=%s", tc.want, want, err, &stdout, &stderr)
			}
			if after, err := os.ReadFile(proof); err != nil || string(after) != "previous certificate" {
				t.Fatal("failed trace replaced the previous certificate")
			}
		})
	}
}

func TestBranchTraceExecution(t *testing.T) {
	binary := cliBinary(t)
	dir := t.TempDir()
	source := []byte("resource buffer payload; session ?Bool.end; recv Bool as x; return x;")
	events := []byte(`{"requests":[{"token":7,"generation":1,"loans":["payload"]}],"max_noncommitting":1,"events":[{"kind":"admit","token":7,"generation":1},{"kind":"poll","progress":0,"control":"wouldBlock","value":true},{"kind":"poll","progress":1,"control":"ok","value":false}]}`)
	for name, data := range map[string][]byte{"source.koto": source, "trace.json": events} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	args := []string{"trace", "-events", filepath.Join(dir, "trace.json"), filepath.Join(dir, "source.koto")}
	cmd := proofCommand(t, binary, args...)
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("branch trace: %v\n%s", err, output)
	}
	var record struct {
		Format       string
		SourceSHA256 string `json:"source_sha256"`
		TraceSHA256  string `json:"trace_sha256"`
		Proof        verify.Evidence
		Execution    trace.Result
		Assumptions  []string
	}
	if err := json.Unmarshal(output, &record); err != nil {
		t.Fatal(err)
	}
	r := record.Execution
	if record.Format != "koto/execution/2" || r.Fragment != "F_branch" || !r.SourceDone || r.RequestsDrained || r.Position != 2 || r.Returned == nil || *r.Returned != (lang.Value{Type: lang.Bool}) || r.Polls != 2 || r.Noncommitting != 1 || len(r.Live) != 1 || len(r.Residual.Resources) != 1 {
		t.Fatalf("incorrect branch report: %s", output)
	}
	if record.SourceSHA256 != verify.Digest(source) || record.TraceSHA256 != verify.Digest(events) || record.Proof.InputsSHA256 == "" || record.Proof.CertificateSHA256 == "" || !strings.Contains(strings.Join(record.Assumptions, ";"), "actual host results") {
		t.Fatalf("missing branch evidence: %s", output)
	}
	if r.Budget == nil || r.Budget.AttemptBound != "2" || r.Budget.RemainingAttemptBound != "0" {
		t.Fatalf("incorrect branch budget: %s", output)
	}
	for name, before := range map[string][]byte{"source.koto": source, "trace.json": events} {
		after, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil || !bytes.Equal(before, after) {
			t.Fatalf("trace rewrote %s", name)
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "trace.json"), bytes.Replace(events, []byte(`,"value":false`), nil, 1), 0600); err != nil {
		t.Fatal(err)
	}
	cmd = proofCommand(t, binary, args...)
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	if err := cmd.Run(); err == nil || stdout.Len() != 0 || !strings.Contains(stderr.String(), "requires value") {
		t.Fatalf("missing receive value: %v; stdout=%s stderr=%s", err, &stdout, &stderr)
	}
}
