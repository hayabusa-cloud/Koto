// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"fmt"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
)

func TestBranchTraceSelectsItsOwnModel(t *testing.T) {
	p := endpoint(t, "session ?Bool.end; recv Bool as x; return x;")
	result, err := trace.Check(p, []byte(`{"requests":[],"events":[]}`), trace.Options{})
	if err != nil || result.Fragment != "F_branch" || !strings.Contains(result.Certificate, "BranchExecution.execute") || result.SourceDone {
		t.Fatalf("branch prefix: %+v; %v", result, err)
	}
}

const releaseSource = "resource buffer payload; session none; release payload; return ();"
const requests = `[{"token":7,"generation":1,"loans":["payload"]},{"token":8,"generation":1,"loans":[]},{"token":7,"generation":2,"loans":["payload"]}]`
const admit = `{"kind":"admit","token":7,"generation":1}`
const terminal = `{"kind":"cqe","token":7,"generation":1,"more":false}`
const ok = `{"kind":"poll","progress":0,"control":"ok"}`

func endpoint(t *testing.T, source string) lang.Endpoint {
	t.Helper()
	p, err := lang.ReadEndpoint("test.koto", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func input(events ...string) []byte {
	return []byte(`{"requests":` + requests + `,"events":[` + strings.Join(events, ",") + `]}`)
}

// Completion order can differ from admission order. Keep the newest live
// borrower first both during a release attempt and in the final certificate.
func TestRequestOrder(t *testing.T) {
	p := endpoint(t, releaseSource)
	events := []string{
		admit,
		`{"kind":"admit","token":8,"generation":1}`,
		`{"kind":"admit","token":7,"generation":2}`,
		`{"kind":"result","token":7,"generation":2}`,
		`{"kind":"result","token":7,"generation":1}`,
		`{"kind":"cancel","token":7,"generation":1}`,
		`{"kind":"cancel","token":7,"generation":2}`,
		`{"kind":"cqe","token":8,"generation":1,"more":false}`,
		`{"kind":"cqe","token":7,"generation":2,"more":true}`,
	}
	r, err := trace.Check(p, input(events...), trace.Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, field := range []string{
		"issued := [⟨7, 2⟩, ⟨8, 1⟩, ⟨7, 1⟩]",
		"live := [⟨7, 2⟩, ⟨7, 1⟩]",
		"results := [⟨7, 1⟩, ⟨7, 2⟩]",
		"cancellations := [⟨7, 2⟩, ⟨7, 1⟩]",
	} {
		if !strings.Contains(r.Certificate, field) {
			t.Errorf("missing %s", field)
		}
	}
	blocked := func(want string) {
		t.Helper()
		if _, err := trace.Check(p, input(append(events, ok)...), trace.Options{}); err == nil || !strings.Contains(err.Error(), want) {
			t.Fatalf("want %s blocking release, got %v", want, err)
		}
	}
	blocked("generation=2")
	events = append(events, `{"kind":"cqe","token":7,"generation":2,"more":false}`)
	blocked("generation=1")
}

func TestRetirement(t *testing.T) {
	p := endpoint(t, releaseSource)
	for _, tc := range []struct {
		name   string
		events []string
		want   string
	}{
		{"terminal permits release", []string{admit, terminal, ok}, ""},
		{"live borrower", []string{admit, ok}, "event 2 (poll): release"},
		{"result is not terminal", []string{admit, `{"kind":"result","token":7,"generation":1}`, ok}, "live request"},
		{"cancel is not terminal", []string{admit, `{"kind":"cancel","token":7,"generation":1}`, ok}, "live request"},
		{"more is not terminal", []string{admit, `{"kind":"cqe","token":7,"generation":1,"more":true}`, ok}, "live request"},
		{"control completion is distinct", []string{admit, `{"kind":"admit","token":8,"generation":1}`, `{"kind":"cqe","token":8,"generation":1,"more":false}`, ok}, "live request"},
		{"all borrowers must finish", []string{admit, `{"kind":"admit","token":7,"generation":2}`, terminal, ok}, "live request (token=7, generation=2)"},
		{"unowned admission", []string{ok, admit}, "borrows released resource"},
		{"readmission", []string{admit, terminal, admit}, "already issued"},
		{"unknown completion", []string{terminal}, "is not live"},
		{"duplicate completion", []string{admit, terminal, terminal}, "is not live"},
		{"wrong generation", []string{admit, `{"kind":"cqe","token":7,"generation":2,"more":false}`}, "is not live"},
		{"undeclared request", []string{`{"kind":"admit","token":9,"generation":1}`}, "undeclared"},
		{"poll after return", []string{ok, ok}, "after source completion"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			result, err := trace.Check(p, input(tc.events...), trace.Options{})
			if tc.want != "" {
				if err == nil || !strings.Contains(err.Error(), tc.want) {
					t.Fatalf("want %q, got %v", tc.want, err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if !result.SourceDone || !result.RequestsDrained || result.Position != 1 || len(result.Residual.Resources) != 0 || len(result.Retired) != 1 {
				t.Fatalf("wrong terminal state: %+v", result)
			}
		})
	}
}

func TestFinitePrefixes(t *testing.T) {
	p := endpoint(t, releaseSource)
	for _, control := range []string{`"wouldBlock"`, `"errMore"`, `"fail","error":23`} {
		result, err := trace.Check(p, input(admit, `{"kind":"poll","progress":5,"control":`+control+`}`), trace.Options{})
		if err != nil {
			t.Fatal(err)
		}
		if result.SourceDone || result.RequestsDrained || result.Position != 0 || len(result.Residual.Resources) != 1 || len(result.Live) != 1 || len(result.Retired) != 0 {
			t.Fatalf("noncommitting state changed: %+v", result)
		}
		if !strings.Contains(result.Certificate, "⟨5, ") {
			t.Fatal("progress was discarded")
		}
	}
	returning := endpoint(t, "resource buffer payload; session !Bool.end; send true; return ();")
	result, err := trace.Check(returning, input(admit, ok), trace.Options{})
	if err != nil || !result.SourceDone || result.RequestsDrained || len(result.Live) != 1 || !result.Residual.HasSession {
		t.Fatalf("return incorrectly drains host: %+v; %v", result, err)
	}
	result, err = trace.Check(returning, input(admit, ok, terminal), trace.Options{})
	if err != nil || !result.SourceDone || !result.RequestsDrained || len(result.Residual.Resources) != 1 {
		t.Fatalf("host completion after return: %+v; %v", result, err)
	}
	result, err = trace.Check(p, []byte(`{"requests":[],"events":[]}`), trace.Options{})
	if err != nil || result.SourceDone || !result.RequestsDrained || !strings.Contains(result.Certificate, "fun _ => []") {
		t.Fatalf("empty prefix: %+v; %v", result, err)
	}
}

func TestTraceSchema(t *testing.T) {
	p := endpoint(t, releaseSource)
	for _, tc := range []struct{ data, want string }{
		{`null`, "requires requests"},
		{`{}`, "requires requests"},
		{`{"requests":[],"events":[]} {}`, "one JSON object"},
		{`{"requests":[],"events":[],"extra":0}`, "unknown field"},
		{`{"requests":[],"events":[],"maxnoncommitting":1}`, "unknown field"},
		{`{"requests":[],"events":[],"max_noncommitting":-1}`, "/max_noncommitting"},
		{`{"requests":[],"events":[],"max_noncommitting":18446744073709551616}`, "/max_noncommitting"},
		{`{"requests":[{"token":1,"generation":1}],"events":[]}`, "loans array"},
		{`{"requests":[{"token":0,"generation":1,"loans":[]}],"events":[]}`, "nonzero"},
		{`{"requests":[{"token":1,"generation":1,"loans":["unknown"]}],"events":[]}`, "unknown resource"},
		{`{"requests":[{"token":1,"generation":1,"loans":["payload","payload"]}],"events":[]}`, "duplicate loan"},
		{`{"requests":[{"token":1,"generation":1,"loans":[]},{"token":1,"generation":1,"loans":[]}],"events":[]}`, "duplicate key"},
		{string(input(`{"kind":"release","token":7,"generation":1}`)), "unknown event kind"},
		{string(input(`{"kind":"cqe","token":7,"generation":1}`)), "more is required"},
		{string(input(admit, `{"kind":"cqe","token":7,"generation":1,"more":true,"more":false}`, ok)), "/events/1/more"},
		{string(input(`{"kind":"admit","token":7,"generation":1,"more":false}`)), "more is required"},
		{string(input(`{"kind":"admit","token":7}`)), "requires token and generation"},
		{string(input(`{"kind":"admit","token":7,"generation":1,"control":"ok"}`)), "poll fields"},
		{string(input(`{"kind":"poll","progress":0,"control":"ok","token":7}`)), "request fields"},
		{string(input(`{"kind":"poll","control":"ok"}`)), "requires progress"},
		{string(input(`{"kind":"poll","progress":0,"control":"failed"}`)), "unknown control"},
		{string(input(`{"kind":"poll","progress":0,"control":"fail"}`)), "fail requires error"},
		{string(input(`{"kind":"poll","progress":0,"control":"ok","error":1}`)), "only allowed with fail"},
		{string(input(`{"kind":"poll","progress":-1,"control":"ok"}`)), "/events/0/progress"},
	} {
		t.Run(tc.want+tc.data, func(t *testing.T) {
			_, err := trace.Check(p, []byte(tc.data), trace.Options{})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}

func TestPollBudget(t *testing.T) {
	const wait = `{"kind":"poll","progress":9,"control":"wouldBlock"}`
	const more = `{"kind":"poll","progress":12,"control":"errMore"}`
	const fail = `{"kind":"poll","progress":5,"control":"fail","error":23}`
	const source = "resource buffer payload; session end; close; release payload; return ();"
	for _, tc := range []struct {
		name, limit, source, wantError string
		events                         []string
		polls, noncommitting           int
		credit                         uint64
		bound, remaining               string
	}{
		{name: "empty prefix", limit: "2", source: source, bound: "6", remaining: "6", credit: 2},
		{name: "zero budget commits", limit: "0", source: source, events: []string{ok, ok}, polls: 2, bound: "2", remaining: "0"},
		{name: "zero budget rejects wait", limit: "0", source: source, events: []string{wait}, wantError: "event 1 (poll): action 1 exceeds max_noncommitting 0"},
		{name: "incomplete with no credit", limit: "2", source: source, events: []string{wait, more}, polls: 2, noncommitting: 2, bound: "6", remaining: "4"},
		{name: "each action has own budget", limit: "1", source: source, events: []string{wait, ok, fail, ok}, polls: 4, noncommitting: 2, credit: 1, bound: "4", remaining: "0"},
		{name: "failure spends credit", limit: "1", source: source, events: []string{more, fail}, wantError: "event 2 (poll): action 1 exceeds max_noncommitting 1"},
		{name: "host events preserve credit", limit: "1", source: source, events: []string{admit, wait, terminal}, polls: 1, noncommitting: 1, bound: "4", remaining: "3"},
		{name: "host completion cannot reset", limit: "1", source: source, events: []string{admit, wait, terminal, more}, wantError: "event 4 (poll): action 1 exceeds max_noncommitting 1"},
		{name: "return leaves live request", limit: "1", source: "resource buffer payload; session end; close; return ();", events: []string{admit, wait, ok}, polls: 2, noncommitting: 1, credit: 1, bound: "2", remaining: "0"},
		{name: "empty program", limit: "18446744073709551615", source: "resource buffer payload; session none; return ();", credit: ^uint64(0), bound: "0", remaining: "0"},
		{name: "bound exceeds uint64", limit: "18446744073709551615", source: source, events: []string{wait}, polls: 1, noncommitting: 1, credit: ^uint64(0) - 1, bound: "36893488147419103232", remaining: "36893488147419103231"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			data := []byte(fmt.Sprintf(`{"requests":%s,"max_noncommitting":%s,"events":[%s]}`, requests, tc.limit, strings.Join(tc.events, ",")))
			result, err := trace.Check(endpoint(t, tc.source), data, trace.Options{})
			if tc.wantError != "" {
				if err == nil || !strings.Contains(err.Error(), tc.wantError) || result.Certificate != "" {
					t.Fatalf("want %q and no certificate, got %+v; %v", tc.wantError, result, err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if result.Polls != tc.polls || result.Noncommitting != tc.noncommitting || result.Budget == nil {
				t.Fatalf("wrong poll counts/budget: %+v", result)
			}
			b := result.Budget
			if b.RemainingCredit != tc.credit || b.AttemptBound != tc.bound || b.RemainingAttemptBound != tc.remaining {
				t.Fatalf("wrong budget: %+v", b)
			}
		})
	}
}
