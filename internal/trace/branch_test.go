// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

const branchSource = `resource buffer payload;
session ?Bool.!Bool.end;
recv Bool as reply;
if reply { send reply; close; release payload; return reply; }
else { send reply; close; release payload; return reply; }`

const pendingValue = `{"kind":"poll","progress":4,"control":"wouldBlock","value":true}`
const receiveFalse = `{"kind":"poll","progress":1,"control":"ok","value":false}`
const receiveTrue = `{"kind":"poll","progress":1,"control":"ok","value":true}`

func TestReleaseFrontierAcrossReceive(t *testing.T) {
	src, err := os.ReadFile("../../examples/execution/handoff.koto")
	if err != nil {
		t.Fatal(err)
	}
	p := program(t, string(src))
	declarations := `{"requests":[{"token":7,"generation":1,"loans":["home","away"]},
		{"token":8,"generation":1,"loans":[]}],"events":[`
	cut := admit + `,{"kind":"admit","token":8,"generation":1}`
	for _, tc := range []struct {
		tail string
		want []int
	}{
		{"", []int{0, 1}},
		{"," + pendingValue, []int{0, 1}},
		{"," + receiveTrue, []int{0}},
		{"," + receiveFalse, []int{1}},
	} {
		report, err := trace.Check(p, []byte(declarations+cut+tc.tail+"]}"))
		if err != nil {
			t.Fatal(err)
		}
		if len(report.Live) != 2 || len(report.ReleaseFrontier) != 1 {
			t.Fatalf("live keys %v, release table %v", report.Live, report.ReleaseFrontier)
		}
		row := report.ReleaseFrontier[0]
		if row.Key != (trace.Key{Token: 7, Generation: 1}) || !slices.Equal(row.Slots, tc.want) {
			t.Fatalf("after %q: got %v, want key (7,1) and slots %v", tc.tail, row, tc.want)
		}
	}
}

func TestReportedImageAddresses(t *testing.T) {
	const image = `["koto/ir/1","session ?Bool.end; recv Bool as x; close; return x;",
		[["branch",4,3],["return",false],["return",true],["close",1],["close",2]]]`
	e, err := lang.ReadEndpoint("role.kir", []byte(image))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		events []string
		pc     int
		done   bool
	}{
		{[]string{pendingValue}, 0, false},
		{[]string{receiveTrue}, 4, false},
		{[]string{receiveTrue, ok}, 2, true},
		{[]string{receiveFalse}, 3, false},
		{[]string{receiveFalse, ok}, 1, true},
	} {
		events := `{"requests":[],"events":[` + strings.Join(tc.events, ",") + `]}`
		result, err := trace.CheckEndpoint(e, []byte(events))
		if err != nil || result.Position != tc.pc || result.SourceDone != tc.done {
			t.Fatalf("events %v: pc=%d done=%t err=%v", tc.events, result.Position, result.SourceDone, err)
		}
	}
}

func TestBranchValuesAndLoans(t *testing.T) {
	p := program(t, branchSource)
	for _, receive := range []string{receiveFalse, receiveTrue} {
		result, err := trace.Check(p, input(admit, pendingValue, receive, ok, ok, terminal, ok))
		if err != nil {
			t.Fatal(err)
		}
		want := receive == receiveTrue
		position := 8
		if want {
			position = 4
		}
		if !result.SourceDone || !result.RequestsDrained || result.Returned == nil || *result.Returned != (lang.Value{Type: lang.Bool, Bool: want}) || result.Position != position || result.Polls != 5 || result.Noncommitting != 1 || len(result.Residual.Resources) != 0 || len(result.Retired) != 1 {
			t.Fatalf("wrong branch state: %+v", result)
		}
	}
	returning := program(t, "resource buffer payload; session ?Bool.end; recv Bool as x; return x;")
	result, err := trace.Check(returning, input(admit, receiveFalse))
	if err != nil || !result.SourceDone || result.RequestsDrained || result.Returned == nil || result.Returned.Bool || len(result.Residual.Resources) != 1 {
		t.Fatalf("return erased custody: %+v; %v", result, err)
	}
	result, err = trace.Check(returning, input(admit, receiveTrue, terminal))
	if err != nil || !result.SourceDone || !result.RequestsDrained || result.Returned == nil || !result.Returned.Bool || len(result.Residual.Resources) != 1 {
		t.Fatalf("completion after source return: %+v; %v", result, err)
	}
}

func TestBranchTraceRejections(t *testing.T) {
	p := program(t, branchSource)
	for _, tc := range []struct {
		name, want string
		events     []string
	}{
		{"missing receive value", "requires value", []string{ok}},
		{"value on send", "only allowed", []string{receiveFalse, receiveTrue}},
		{"value on host", "poll fields", []string{`{"kind":"admit","token":7,"generation":1,"value":false}`}},
		{"early release", "live request", []string{admit, receiveFalse, ok, ok, ok}},
		{"cancel does not release", "live request", []string{admit, receiveFalse, ok, ok, `{"kind":"cancel","token":7,"generation":1}`, ok}},
		{"result does not release", "live request", []string{admit, receiveTrue, ok, ok, `{"kind":"result","token":7,"generation":1}`, ok}},
		{"nonterminal completion", "live request", []string{admit, receiveTrue, ok, ok, `{"kind":"cqe","token":7,"generation":1,"more":true}`, ok}},
		{"after return", "after source completion", []string{receiveFalse, ok, ok, ok, ok}},
		{"wrong generation", "not live", []string{admit, receiveFalse, `{"kind":"cqe","token":7,"generation":2,"more":false}`}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			result, err := trace.Check(p, input(tc.events...))
			if err == nil || !strings.Contains(err.Error(), tc.want) || result.Certificate != "" {
				t.Fatalf("want %q and no certificate, got %+v; %v", tc.want, result, err)
			}
		})
	}
	for _, source := range []string{
		"session ?Bool.end; recv Bool; return ();",
		"session ?Unit.end; recv Unit as x; return x;",
	} {
		if _, err := trace.Check(program(t, source), []byte(`{"requests":[],"events":[`+receiveTrue+`]}`)); err == nil || !strings.Contains(err.Error(), "only allowed") {
			t.Fatalf("unexpected value admitted: %v", err)
		}
	}
}

func TestBranchPollingBudget(t *testing.T) {
	p := program(t, branchSource)
	for _, control := range []string{`"wouldBlock"`, `"errMore"`, `"fail","error":5`} {
		wait := `{"kind":"poll","progress":9,"control":` + control + `,"value":true}`
		data := `{"requests":[],"max_noncommitting":1,"events":[` + wait + `]}`
		result, err := trace.Check(p, []byte(data))
		if err != nil || result.Position != 0 || result.SourceDone || result.Returned != nil || result.Budget == nil || result.Budget.RemainingCredit != 0 || result.Budget.AttemptBound != "8" || result.Budget.RemainingAttemptBound != "7" {
			t.Fatalf("pending receive committed: %+v; %v", result, err)
		}
	}
	data := `{"requests":` + requests + `,"max_noncommitting":1,"events":[` + strings.Join([]string{admit, pendingValue, terminal, pendingValue}, ",") + `]}`
	if _, err := trace.Check(p, []byte(data)); err == nil || !strings.Contains(err.Error(), "exceeds max_noncommitting") {
		t.Fatalf("host completion replenished credit: %v", err)
	}
	data = `{"requests":[],"max_noncommitting":0,"events":[` + receiveFalse + `,{"kind":"poll","progress":0,"control":"wouldBlock"}]}`
	result, err := trace.Check(p, []byte(data))
	if err == nil || err.Error() != "event 2 (poll): graph position 5 exceeds max_noncommitting 0" || result.Certificate != "" {
		t.Fatalf("want false-arm graph position and no certificate, got %+v; %v", result, err)
	}
}

func TestBranchTraceCertificates(t *testing.T) {
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skipf("pinned Lean unavailable: %v", err)
	}
	var batch strings.Builder
	batch.WriteString("import Proof\n")
	var final trace.Result
	for i, tc := range []struct {
		source string
		data   []byte
	}{
		{branchSource, input(admit, pendingValue, receiveFalse, ok, ok, terminal, ok)},
		{branchSource, input(receiveTrue, ok, ok, ok)},
		{branchSource, []byte(`{"requests":[],"max_noncommitting":1,"events":[` + pendingValue + `]}`)},
		{branchSource, []byte(`{"requests":[],"max_noncommitting":18446744073709551615,"events":[` + receiveFalse + `]}`)},
		{"resource buffer payload; session ?Bool.end; recv Bool as x; return x;", input(admit, receiveTrue)},
		{"resource buffer payload; session ?Bool.end; recv Bool as x; return x;", input(admit, receiveFalse, terminal)},
		{"session ?Unit.end; recv Unit as x; return x;", []byte(`{"requests":[],"events":[` + ok + `]}`)},
		{"session none; if false { return true; } else { return false; }", []byte(`{"requests":[],"events":[]}`)},
		{"session ?Bool.?Bool.end; recv Bool as x; recv Bool as y; if y { return x; } else { return y; }", []byte(`{"requests":[],"events":[` + receiveTrue + `,` + receiveFalse + `]}`)},
	} {
		result, err := trace.Check(program(t, tc.source), tc.data)
		if err != nil {
			t.Fatalf("case %d: %v", i, err)
		}
		certificate := strings.TrimPrefix(result.Certificate, "import Proof\n")
		certificate = strings.ReplaceAll(certificate, "BranchCertificate", fmt.Sprintf("BranchSource%d", i))
		certificate = strings.ReplaceAll(certificate, "BranchTraceCertificate", fmt.Sprintf("BranchTrace%d", i))
		batch.WriteString(certificate)
		final = result
	}
	if _, err := verify.Check(t.Context(), batch.String()); err != nil {
		t.Fatal(err)
	}
	// Report an impossible terminal program counter while keeping the source
	// replay and its resource ledger intact. The graph replay must reject it.
	certificate := strings.Replace(final.Certificate, fmt.Sprintf("⟨%d, finalState.source.state⟩", final.Position), "⟨0, finalState.source.state⟩", 1)
	if _, err := verify.Check(t.Context(), certificate); err == nil || !strings.Contains(err.Error(), "machineExecute") || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected exact graph-position rejection, got %v", err)
	}
	pending, err := trace.Check(program(t, releaseSource), input(admit))
	if err != nil {
		t.Fatal(err)
	}
	// Keep the reached state and request key intact, but drop the live blocker's row.
	forged := strings.Replace(pending.Certificate, ":= [(⟨7, 1⟩, [⟨.buffer, 0⟩])]", ":= []", 1)
	if forged == pending.Certificate {
		t.Fatal("test did not alter the release table")
	}
	if _, err := verify.Check(t.Context(), forged); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected missing release row to fail Lean checking, got %v", err)
	}
}
