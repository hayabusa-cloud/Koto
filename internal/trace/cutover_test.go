// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func handoffTrace(t testing.TB) (lang.Endpoint, []byte) {
	t.Helper()
	src, err := os.ReadFile("../../examples/execution/handoff.koto")
	if err != nil {
		t.Fatal(err)
	}
	ep, err := lang.ReadEndpoint("handoff.koto", src)
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile("../../examples/execution/cutover.json")
	if err != nil {
		t.Fatal(err)
	}
	return ep, data
}

func BenchmarkCutoverReplay(b *testing.B) {
	ep, data := handoffTrace(b)
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(data, &fields); err != nil {
		b.Fatal(err)
	}
	run := func(name string, wantHandoff bool) {
		input, err := json.Marshal(fields)
		if err != nil {
			b.Fatal(err)
		}
		b.Run(name, func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				r, err := trace.Check(ep, input, trace.Options{})
				if err != nil || !r.SourceDone || !r.RequestsDrained || (r.Cutover != nil) != wantHandoff {
					b.Fatalf("unexpected replay: %+v, %v", r, err)
				}
			}
		})
	}
	run("handoff", true)
	delete(fields, "cutover")
	run("physical", false)
}

func TestCutover(t *testing.T) {
	ep, data := handoffTrace(t)
	result, err := trace.Check(ep, data, trace.Options{})
	if err != nil {
		t.Fatal(err)
	}
	c := result.Cutover
	if c == nil || c.Grants != 3 || c.Stale != 4 || c.Refused != 2 || c.Ticket != 8 || !result.SourceDone || !result.RequestsDrained {
		t.Fatalf("wrong handoff %+v", result)
	}
	p := endpoint(t, "session ?Bool.?Bool.end; recv Bool; recv Bool as x; close; return x;")
	first := `{"op":"poll","ticket":0,"event":0}`
	second := `{"op":"poll","ticket":1,"event":1}`
	check := func(rows, want string) {
		t.Helper()
		data := `{"requests":[],"events":[` + ok + "," + receiveTrue + `],"cutover":[` + rows + `]}`
		got, err := trace.Check(p, []byte(data), trace.Options{})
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

func TestCutoverMatchesSendValueAcrossPositions(t *testing.T) {
	p := endpoint(t, "session !Bool.!Bool.!Bool.end; send true; send false; send true; close; return ();")
	// The first offer has the wrong payload. The second offers the same
	// send at a different position. Accepting it must advance from position 0.
	data := `{"requests":[],"events":[` + ok + "," + ok + `],"cutover":[
		{"op":"poll","ticket":0,"offer":{"position":1,"progress":0,"control":"ok"}},
		{"op":"poll","ticket":0,"offer":{"position":2,"progress":0,"control":"ok"}},
		{"op":"poll","ticket":1,"event":0},
		{"op":"poll","ticket":1,"event":1}
	]}`
	got, err := trace.Check(p, []byte(data), trace.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if got.Position != 2 || got.Cutover.Ticket != 2 || got.Cutover.Refused != 2 {
		t.Fatalf("position %d, cutover %+v", got.Position, got.Cutover)
	}
}

func TestDrainedGrantRequiresEveryTerminalAtTheCut(t *testing.T) {
	// The source has returned and neither request borrows a source buffer.
	// Both requests still belong to the I/O custodian until their own terminals.
	p := endpoint(t, "session none; return ();")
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
		got, err := trace.Check(p, []byte(data), trace.Options{})
		if cut == 0 || cut == len(rows) {
			if err != nil || got.Cutover.Grants != 1 || got.Cutover.Ticket != 1 || !got.SourceDone || !got.RequestsDrained {
				t.Fatalf("drained cut %d: %+v, %v", cut, got.Cutover, err)
			}
			continue
		}
		generation := "1"
		if cut >= 4 {
			generation = "2"
		}
		want := "I/O custodian still holds live request (token=7, generation=" + generation + ")"
		if err == nil || !strings.Contains(err.Error(), want) || got.Certificate != "" {
			t.Fatalf("cut %d left a live request: %v", cut, err)
		}
	}
}

func TestFlatCutoverCertificate(t *testing.T) {
	p := endpoint(t, releaseSource)
	data := `{"requests":` + requests + `,"events":[` + admit + "," + terminal + "," + ok + `],
	"cutover":[{"op":"host","event":0},{"op":"take"},{"op":"poll","ticket":1,"offer":{"position":0,"progress":0,"control":"ok"}},
	{"op":"host","event":1},{"op":"poll","ticket":1,"event":2},{"op":"poll","ticket":1,"event":2}]}`
	result, err := trace.Check(p, []byte(data), trace.Options{})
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
			r, err := trace.Check(endpoint(t, string(src)), data, trace.Options{})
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
	got, err := trace.Check(endpoint(t, releaseSource), []byte(data), trace.Options{})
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
	p := endpoint(t, string(src))
	out, err := trace.Check(p, data, trace.Options{})
	if err != nil || out.SourceDone || len(out.Live) != 1 || out.Position != 2 || out.Cutover.Refused != 1 || out.Cutover.Ticket != 2 {
		t.Fatalf("stopped at a refused release: %+v, %v", out, err)
	}
	source := endpoint(t, "session ?Bool.?Bool.end; recv Bool; recv Bool as x; close; return x;")
	rows := []string{
		`{"op":"poll","ticket":0,"offer":{"position":0,"progress":0,"control":"ok"}}`,
		`{"op":"poll","ticket":1,"offer":{"position":1,"progress":1,"control":"ok","value":true}}`,
	}
	check := func(row string, want string) {
		t.Helper()
		data := `{"requests":[],"events":[` + ok + "," + receiveTrue + `],"cutover":[` + row + `]}`
		r, err := trace.Check(source, []byte(data), trace.Options{})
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
	r, err := trace.Check(source, []byte(`{"requests":[],"events":[],"cutover":[`+rows[0]+`]}`), trace.Options{})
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
	r, err := trace.Check(ep, []byte(data), trace.Options{})
	if err != nil || !r.SourceDone || r.Position != 2 || r.Cutover.Ticket != 2 {
		t.Fatalf("reordered image: %+v, %v", r, err)
	}
	wrong := strings.Replace(data, `"position":4`, `"position":1`, 1)
	if _, err := trace.Check(ep, []byte(wrong), trace.Options{}); err == nil || !strings.Contains(err.Error(), "does not offer") {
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

func TestInlineReceivePlaceholders(t *testing.T) {
	p := endpoint(t, "session ?Bool.end; recv Bool as vote; close; return vote;")
	const recording = `{"requests":[],"events":[{"kind":"poll",%s%s}],
		"cutover":[{"op":"take"},{"op":"poll","ticket":1,"offer":{"position":0,%s%s}}]}`
	values := []string{"", `,"value":false`, `,"value":true`}
	for _, control := range []string{`"wouldBlock"`, `"errMore"`, `"fail","error":5`} {
		reply := `"progress":4,"control":` + control
		var certificate string
		for _, event := range values {
			for _, offer := range values {
				data := fmt.Sprintf(recording, reply, event, reply, offer)
				r, err := trace.Check(p, []byte(data), trace.Options{})
				if err != nil || r.Position != 0 || r.Cutover == nil || r.Cutover.Ticket != 2 {
					t.Fatalf("pending receive %s: %+v, %v", data, r.Cutover, err)
				}
				if certificate == "" {
					certificate = r.Certificate
				} else if r.Certificate != certificate {
					t.Fatalf("placeholder changed the certificate: %s", data)
				}
			}
		}
	}
}

func TestInlineReceivePayload(t *testing.T) {
	const source = "session ?Bool.?Bool.end; recv Bool; recv Bool as vote; close; return vote;"
	// Both instructions receive a Boolean. Only position 1 binds it.
	const discard = `{"position":0,"control":"ok","progress":1}`
	const bind = `{"position":1,"control":"ok","progress":1,"value":false}`
	const wait = `{"position":0,"control":"wouldBlock","progress":4}`
	offer := func(ticket int, reply string) string {
		return fmt.Sprintf(`{"op":"poll","ticket":%d,"offer":%s}`, ticket, reply)
	}
	input := func(events string, commands ...string) []byte {
		return []byte(`{"requests":[],"events":[{"kind":"poll","control":"ok","progress":1},` +
			events + `],"cutover":[` + strings.Join(commands, ",") + `]}`)
	}
	const take = `{"op":"take"}`
	p := endpoint(t, source)
	for _, tc := range []struct {
		name string
		data []byte
	}{
		{"absent for false", input(receiveFalse, offer(0, discard), take, offer(2, discard))},
		{"false for absent", input(receiveFalse, offer(0, bind), take, offer(2, bind))},
		{"absent for true", input(receiveTrue, offer(0, discard), take, offer(2, discard))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r, err := trace.Check(p, tc.data, trace.Options{})
			if err == nil || !strings.Contains(err.Error(), "disagrees with physical event") || r.Certificate != "" {
				t.Fatalf("mismatched receive: cutover=%+v err=%v", r.Cutover, err)
			}
		})
	}

	// The physical wait carries a true placeholder. The worker omits it.
	// Only the following successful receive binds the vote to false.
	const events = pendingValue + "," + receiveFalse
	r, err := trace.Check(p, input(events, offer(0, discard), take,
		offer(0, discard), offer(2, wait), offer(3, bind)), trace.Options{})
	if err != nil || r.Cutover == nil || r.Cutover.Ticket != 4 || r.Cutover.Stale != 1 || r.Noncommitting != 1 {
		t.Fatalf("valid cutover: %+v, %v", r.Cutover, err)
	}
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skipf("pinned Lean unavailable: %v", err)
	}
	if _, err := verify.Check(t.Context(), r.Certificate); err != nil {
		t.Fatal(err)
	}
	// Changing only the offered address and its binding leaves the erased
	// action and bit unchanged. The checked schedule must still reject it.
	forged := strings.Replace(r.Certificate, "offerAt 1 true", "offerAt 0 false", 1)
	if forged == r.Certificate {
		t.Fatal("missing bound offer")
	}
	if _, err := verify.Check(t.Context(), forged); err == nil || !strings.Contains(err.Error(), "readSchedule") {
		t.Fatalf("wrong binding was accepted or did not reach the proof: %v", err)
	}
}
