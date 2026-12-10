// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func TestCutover(t *testing.T) {
	src, err := os.ReadFile("../../examples/execution/handoff.koto")
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile("../../examples/execution/cutover.json")
	if err != nil {
		t.Fatal(err)
	}
	result, err := trace.Check(program(t, string(src)), data)
	if err != nil {
		t.Fatal(err)
	}
	c := result.Cutover
	if c == nil || c.Grants != 3 || c.Stale != 4 || c.Refused != 2 || c.Ticket != 8 || !result.SourceDone || !result.RequestsDrained {
		t.Fatalf("wrong handoff %+v", result)
	}
	p := program(t, "session ?Bool.?Bool.end; recv Bool; recv Bool as x; close; return x;")
	first := `{"op":"poll","ticket":0,"event":0}`
	second := `{"op":"poll","ticket":1,"event":1}`
	check := func(rows, want string) {
		t.Helper()
		data := `{"requests":[],"events":[` + ok + "," + receiveTrue + `],"cutover":[` + rows + `]}`
		got, err := trace.Check(p, []byte(data))
		if want == "" {
			if err != nil || got.Cutover.Ticket != 2 || got.Cutover.Refused != 0 {
				t.Fatalf("valid sequence: %+v, %v", got, err)
			}
		} else if err == nil || !strings.Contains(err.Error(), want) || got.Certificate != "" {
			t.Fatalf("want %q, got %v", want, err)
		}
	}
	check(first+","+second, "")
	check(`{"op":"poll","ticket":0,"event":1},`+first+","+second, "accepted poll 1, expected 0")
	check(first+`,{"op":"poll","ticket":1,"event":0},`+second, "accepted poll 0, expected 1")
	check(first, "covers 1 of 2")
	check(`{"op":"poll","ticket":1,"event":0}`, "has not been issued")
	check(`{"op":"host","event":0}`, "physical host event")
	check(`{"op":"take","ticket":0}`, "no operands")
	check(`{"op":"take-drained","event":0}`, "no operands")
	check(`{"op":"poll","ticket":0,"event":-1}`, "event index")
	check(`{"op":"bogus","event":0}`, "unknown operation")
}

func TestDrainedGrantRequiresEveryTerminalAtTheCut(t *testing.T) {
	// The source has returned and neither request borrows a source buffer.
	// Both requests still belong to the I/O custodian until their own terminals.
	p := program(t, "session none; return ();")
	const registry = `[{"token":7,"generation":1,"loans":[]},{"token":7,"generation":2,"loans":[]}]`
	const events = `[{"kind":"admit","token":7,"generation":1},
		{"kind":"result","token":7,"generation":1},
		{"kind":"cqe","token":7,"generation":1,"more":true},
		{"kind":"admit","token":7,"generation":2},
		{"kind":"cqe","token":7,"generation":1,"more":false},
		{"kind":"cancel","token":7,"generation":2},
		{"kind":"cqe","token":7,"generation":2,"more":false}]`
	rows := []string{
		`{"op":"host","event":0}`, `{"op":"host","event":1}`, `{"op":"host","event":2}`,
		`{"op":"host","event":3}`, `{"op":"host","event":4}`, `{"op":"host","event":5}`,
		`{"op":"host","event":6}`,
	}
	for cut := 0; cut <= len(rows); cut++ {
		schedule := append([]string{}, rows[:cut]...)
		schedule = append(schedule, `{"op":"take-drained"}`)
		schedule = append(schedule, rows[cut:]...)
		data := `{"requests":` + registry + `,"events":` + events + `,"cutover":[` + strings.Join(schedule, ",") + `]}`
		got, err := trace.Check(p, []byte(data))
		if cut == 0 || cut == len(rows) {
			if err != nil || got.Cutover.Grants != 1 || got.Cutover.Ticket != 1 || !got.SourceDone || !got.RequestsDrained {
				t.Fatalf("drained cut %d: %+v, %v", cut, got.Cutover, err)
			}
			continue
		}
		if err == nil || !strings.Contains(err.Error(), "I/O custodian still holds live request") || got.Certificate != "" {
			t.Fatalf("cut %d left a live request: %v", cut, err)
		}
	}
}

func TestFlatCutoverCertificate(t *testing.T) {
	p := program(t, releaseSource)
	data := `{"requests":` + requests + `,"events":[` + admit + "," + terminal + "," + ok + `],
	"cutover":[{"op":"host","event":0},{"op":"take"},{"op":"poll","ticket":1,"offer":{"position":0,"progress":0,"control":"ok"}},
	{"op":"host","event":1},{"op":"poll","ticket":1,"event":2},{"op":"poll","ticket":1,"event":2}]}`
	result, err := trace.Check(p, []byte(data))
	if err != nil {
		t.Fatal(err)
	}
	c := result.Cutover
	if c.Grants != 1 || c.Refused != 1 || c.Stale != 1 || c.Ticket != 2 {
		t.Fatalf("wrong accounting %+v", c)
	}
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skipf("pinned Lean unavailable: %v", err)
	}
	if _, err := verify.Check(t.Context(), result.Certificate); err != nil {
		t.Fatal(err)
	}
	for _, change := range [][2]string{
		{"Cutover.Counts := ⟨1,1,1⟩", "Cutover.Counts := ⟨1,0,1⟩"},
		{"offerAt 0 false", "offerAt 1 false"},
		{".take,", ".takeDrained,"},
	} {
		forged := strings.Replace(result.Certificate, change[0], change[1], 1)
		if forged == result.Certificate {
			t.Fatalf("certificate lacks %q", change[0])
		}
		if _, err := verify.Check(t.Context(), forged); err == nil || !strings.Contains(err.Error(), "decide") {
			t.Fatalf("accepted forged %q or failed before its proof: %v", change[1], err)
		}
	}
}

func TestRetryPolicyAtCut(t *testing.T) {
	for _, tc := range []struct {
		name, endpoint, events, namespace, fits string
		credit                                  uint64
	}{
		{"pending", "release", "retry-cut", "TraceCertificate", "False", 0},
		{"returned", "handoff", "cutover", "BranchTraceCertificate", "True", 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src, err := os.ReadFile("../../examples/execution/" + tc.endpoint + ".koto")
			if err != nil {
				t.Fatal(err)
			}
			data, err := os.ReadFile("../../examples/execution/" + tc.events + ".json")
			if err != nil {
				t.Fatal(err)
			}
			r, err := trace.Check(program(t, string(src)), data)
			if err != nil {
				t.Fatal(err)
			}
			if r.Budget == nil || r.Budget.RemainingCredit != tc.credit {
				t.Fatalf("wrong inherited credit: %+v", r.Budget)
			}
			if _, err := verify.InspectToolchain(t.Context()); err != nil {
				if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
					t.Fatal(err)
				}
				t.Skipf("pinned Lean unavailable: %v", err)
			}
			// State 0 can retry indefinitely. State 1 cannot reach it or spend any credit.
			// The returned source can accept either entry.
			const checks = `
private def worker : RetryPolicy.Graph 2 := fun s => if s = 0 then [(1,0)] else [(0,1)]
example : Cutover.Progress.Fits loans cutEnd (RetryPolicy.edges worker) 1 cutEvents retryLimit :=
  (retry_policy worker 1 (by decide)).mp (by decide)
example : Cutover.Progress.Fits loans cutEnd (RetryPolicy.edges worker) 0 cutEvents retryLimit ↔ `
			ns := "Koto." + tc.namespace
			cert := r.Certificate + "\nnamespace " + ns + "\n" + checks + tc.fits +
				" := by rw [← retry_policy worker 0 (by decide)]; decide\nend " + ns + "\n"
			if _, err := verify.Check(t.Context(), cert); err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestGrantCannotReplenishRetryCredit(t *testing.T) {
	const waiting = `{"kind":"poll","control":"wouldBlock","progress":0}`
	data := `{"max_noncommitting":1,"requests":` + requests + `,"events":[` + admit + "," + waiting + "," + waiting + `],
	"cutover":[{"op":"host","event":0},{"op":"poll","ticket":0,"event":1},
	{"op":"take"},{"op":"poll","ticket":2,"event":2}]}`
	got, err := trace.Check(program(t, releaseSource), []byte(data))
	if err == nil || !strings.Contains(err.Error(), "exceeds max_noncommitting") || got.Certificate != "" {
		t.Fatalf("extra wait at a fresh ticket: %v", err)
	}
}

func TestOffersWithoutAPhysicalEvent(t *testing.T) {
	src, err := os.ReadFile("../../examples/execution/handoff.koto")
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile("../../examples/execution/blocked.json")
	if err != nil {
		t.Fatal(err)
	}
	p := program(t, string(src))
	out, err := trace.Check(p, data)
	if err != nil || out.SourceDone || len(out.Live) != 1 || out.Position != 2 || out.Cutover.Refused != 1 || out.Cutover.Ticket != 2 {
		t.Fatalf("stopped at a refused release: %+v, %v", out, err)
	}
	source := program(t, "session ?Bool.?Bool.end; recv Bool; recv Bool as x; close; return x;")
	rows := []string{
		`{"op":"poll","ticket":0,"offer":{"position":0,"progress":0,"control":"ok"}}`,
		`{"op":"poll","ticket":1,"offer":{"position":1,"progress":1,"control":"ok","value":true}}`,
	}
	check := func(row string, want string) {
		t.Helper()
		data := `{"requests":[],"events":[` + ok + "," + receiveTrue + `],"cutover":[` + row + `]}`
		r, err := trace.Check(source, []byte(data))
		if want == "" {
			if err != nil || r.Cutover.Ticket != 2 {
				t.Fatalf("inline polls: %+v %v", r, err)
			}
		} else if err == nil || !strings.Contains(err.Error(), want) || r.Certificate != "" {
			t.Fatalf("want %q, got %v", want, err)
		}
	}
	valid := strings.Join(rows, ",")
	check(valid, "")
	check(strings.Replace(valid, `"progress":1`, `"progress":2`, 1), "disagrees with physical event")
	check(strings.Replace(valid, `"value":true`, `"value":false`, 1), "disagrees with physical event")
	check(strings.Replace(valid, `"position":1`, `"position":300`, 1), "does not offer")
	check(strings.Replace(valid, `"position":1`, `"position":-1`, 1), "does not offer")
	check(strings.Replace(valid, `"position":1,`, "", 1), "requires its own source position")
	check(strings.Replace(valid, `"offer"`, `"event":0,"offer"`, 1), "excludes an event index")
	check(strings.Replace(valid, `"value":true`, `"value":null`, 1), "requires value")
	check(strings.Replace(valid, `"control":"ok"`, `"control":"fail","error":3`, 1), "disagrees with physical event")
	// A ready first receive cannot be hidden by declaring an empty physical log.
	r, err := trace.Check(source, []byte(`{"requests":[],"events":[],"cutover":[`+rows[0]+`]}`))
	if err == nil || !strings.Contains(err.Error(), "disagrees with physical event") || r.Certificate != "" {
		t.Fatalf("unrecorded accepted offer: %v", err)
	}
}

func TestOfferInReorderedImage(t *testing.T) {
	const image = `["koto/ir/1","session ?Bool.end; recv Bool as x; close; return x;",
		[["branch",4,3],["return",false],["return",true],["close",1],["close",2]]]`
	ep, err := lang.ReadEndpoint("role.kir", []byte(image))
	if err != nil {
		t.Fatal(err)
	}
	data := `{"requests":[],"events":[` + receiveTrue + "," + ok + `],"cutover":[
		{"op":"poll","ticket":0,"offer":{"position":0,"progress":1,"control":"ok","value":true}},
		{"op":"poll","ticket":1,"offer":{"position":4,"progress":0,"control":"ok"}}]}`
	r, err := trace.CheckEndpoint(ep, []byte(data))
	if err != nil || !r.SourceDone || r.Position != 2 || r.Cutover.Ticket != 2 {
		t.Fatalf("reordered image: %+v, %v", r, err)
	}
	wrong := strings.Replace(data, `"position":4`, `"position":1`, 1)
	if _, err := trace.CheckEndpoint(ep, []byte(wrong)); err == nil || !strings.Contains(err.Error(), "does not offer") {
		t.Fatalf("return address: %v", err)
	}
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skipf("pinned Lean unavailable: %v", err)
	}
	if _, err := verify.CheckImage(t.Context(), r.Certificate, []byte(image)); err != nil {
		t.Fatal(err)
	}
	other := strings.Replace(image, `["close",2]`, `["close",1]`, 1)
	if _, err := verify.CheckImage(t.Context(), r.Certificate, []byte(other)); err == nil ||
		!strings.Contains(err.Error(), "graph") {
		t.Fatalf("certificate replay against another graph: %v", err)
	}
}
