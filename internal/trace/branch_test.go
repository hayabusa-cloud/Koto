// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"errors"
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

func TestContinuationSyntax(t *testing.T) {
	p := endpoint(t, branchSource)
	const prefix = `{"requests":[],"events":[]}`
	for _, edit := range []string{
		"", "return true", "return true; return false;", "release other; return true;",
		"session none; return true;", "return true; go {}", "let alias = payload; release alias; return true;",
	} {
		if _, err := trace.Check(p, []byte(prefix), trace.Options{Edit: []byte(edit)}); !errors.Is(err, trace.ErrEditSyntax) {
			t.Errorf("expected an edit syntax error for %q, got %v", edit, err)
		}
	}
}

func TestEditLocationIsDiagnosticOnly(t *testing.T) {
	p := endpoint(t, branchSource)
	const prefix = `{"requests":[],"events":[]}`
	certificate := func(path string) string {
		t.Helper()
		r, err := trace.Check(p, []byte(prefix), trace.Options{
			Edit: []byte("recv Bool as x; send x; close; release payload; return x;"), EditPath: path,
		})
		if err != nil {
			t.Fatal(err)
		}
		return r.Certificate
	}
	if certificate("body.koto") != certificate("another/filename.koto") {
		t.Fatal("moving an unchanged proposal changed its certificate")
	}
}

func TestReleaseFrontierAcrossReceive(t *testing.T) {
	src, err := os.ReadFile("../../examples/execution/handoff.koto")
	if err != nil {
		t.Fatal(err)
	}
	p := endpoint(t, string(src))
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
		report, err := trace.Check(p, []byte(declarations+cut+tc.tail+"]}"), trace.Options{})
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

func TestSharedReleaseLocation(t *testing.T) {
	const source = `resource buffer payload;
session ?Bool.?Bool.end;
recv Bool as first;
recv Bool as second;
let won = first && !second;
let held = payload;
if won {
  close;
  release held;
  return ();
} else {
  close;
  release held;
  return ();
}`
	ep := endpoint(t, source)
	tree, _, err := ep.Elaborate()
	if err != nil {
		t.Fatal(err)
	}
	code := ep.Graph(tree)
	if len(code) != 5 {
		t.Fatalf("expected two receives and one shared close, release and return, got %d rows", len(code))
	}
	image, err := lang.ReadEndpoint("shared.kir", lang.EncodeImage(source, code))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		endpoint lang.Endpoint
		path     string
	}{{ep, "test.koto"}, {image, "shared.kir"}} {
		for _, arm := range []struct {
			second string
			line   int
		}{{receiveFalse, 9}, {receiveTrue, 13}} {
			events := input(receiveTrue, admit, pendingValue, arm.second, ok, ok)
			_, err := trace.Check(tc.endpoint, events, trace.Options{})
			want := fmt.Sprintf("release %q at %s:%d:3 blocked by live request", "payload", tc.path, arm.line)
			if err == nil || !strings.Contains(err.Error(), want) {
				t.Errorf("want %s, got %v", want, err)
			}
		}
	}
}

func TestSharedReleaseFrontier(t *testing.T) {
	// Every vote changes the next send, but all 65,536 paths reach the
	// same first release. The worker moves while the buffer is on loan.
	const rounds = 16
	var src strings.Builder
	fmt.Fprintf(&src, "resource buffer payload; session %send;\n", strings.Repeat("?Bool.!Bool.", rounds))
	for i := range rounds {
		fmt.Fprintf(&src, "recv Bool as vote%[1]d; send vote%[1]d;\n", i)
	}
	src.WriteString("close; release payload; return ();")
	const data = `{"requests":[{"token":7,"generation":1,"loans":["payload"]}],
		"events":[` + admit + `],"cutover":[{"op":"host","event":0},{"op":"take"}]}`
	r, err := trace.Check(endpoint(t, src.String()), []byte(data), trace.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.ReleaseFrontier) != 1 || r.ReleaseFrontier[0].Key != (trace.Key{Token: 7, Generation: 1}) ||
		!slices.Equal(r.ReleaseFrontier[0].Slots, []int{0}) {
		t.Fatalf("unexpected first releases: %+v", r.ReleaseFrontier)
	}
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skipf("pinned Lean unavailable: %v", err)
	}
	const compare = `
namespace Koto.BranchTraceCertificate
example : HandoffObservation.check loans loans finalState.lifetime
    finalState.source.program finalState.source.program = true := by decide
example : HandoffObservation.check loans (fun _ => []) finalState.lifetime
    finalState.source.program finalState.source.program = false := by decide
end Koto.BranchTraceCertificate
`
	if _, err := verify.Check(t.Context(), r.Certificate+compare); err != nil {
		t.Fatal(err)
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
		result, err := trace.Check(e, []byte(events), trace.Options{})
		if err != nil || result.Position != tc.pc || result.SourceDone != tc.done {
			t.Fatalf("events %v: pc=%d done=%t err=%v", tc.events, result.Position, result.SourceDone, err)
		}
	}
}

func TestBranchValuesAndLoans(t *testing.T) {
	p := endpoint(t, branchSource)
	for _, receive := range []string{receiveFalse, receiveTrue} {
		result, err := trace.Check(p, input(admit, pendingValue, receive, ok, ok, terminal, ok), trace.Options{})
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
	returning := endpoint(t, "resource buffer payload; session ?Bool.end; recv Bool as x; return x;")
	result, err := trace.Check(returning, input(admit, receiveFalse), trace.Options{})
	if err != nil || !result.SourceDone || result.RequestsDrained || result.Returned == nil || result.Returned.Bool || len(result.Residual.Resources) != 1 {
		t.Fatalf("return erased custody: %+v; %v", result, err)
	}
	result, err = trace.Check(returning, input(admit, receiveTrue, terminal), trace.Options{})
	if err != nil || !result.SourceDone || !result.RequestsDrained || result.Returned == nil || !result.Returned.Bool || len(result.Residual.Resources) != 1 {
		t.Fatalf("completion after source return: %+v; %v", result, err)
	}
}

func TestBranchTraceRejections(t *testing.T) {
	p := endpoint(t, branchSource)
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
			result, err := trace.Check(p, input(tc.events...), trace.Options{})
			if err == nil || !strings.Contains(err.Error(), tc.want) || result.Certificate != "" {
				t.Fatalf("want %q and no certificate, got %+v; %v", tc.want, result, err)
			}
		})
	}
	for _, source := range []string{
		"session ?Bool.end; recv Bool; return ();",
		"session ?Unit.end; recv Unit as x; return x;",
	} {
		if _, err := trace.Check(endpoint(t, source), []byte(`{"requests":[],"events":[`+receiveTrue+`]}`), trace.Options{}); err == nil || !strings.Contains(err.Error(), "only allowed") {
			t.Fatalf("unexpected value admitted: %v", err)
		}
	}
}

func TestBranchPollingBudget(t *testing.T) {
	p := endpoint(t, branchSource)
	for _, control := range []string{`"wouldBlock"`, `"errMore"`, `"fail","error":5`} {
		wait := `{"kind":"poll","progress":9,"control":` + control + `,"value":true}`
		data := `{"requests":[],"max_noncommitting":1,"events":[` + wait + `]}`
		result, err := trace.Check(p, []byte(data), trace.Options{})
		if err != nil || result.Position != 0 || result.SourceDone || result.Returned != nil || result.Budget == nil || result.Budget.RemainingCredit != 0 || result.Budget.AttemptBound != "8" || result.Budget.RemainingAttemptBound != "7" {
			t.Fatalf("pending receive committed: %+v; %v", result, err)
		}
	}
	data := `{"requests":` + requests + `,"max_noncommitting":1,"events":[` + strings.Join([]string{admit, pendingValue, terminal, pendingValue}, ",") + `]}`
	if _, err := trace.Check(p, []byte(data), trace.Options{}); err == nil || !strings.Contains(err.Error(), "exceeds max_noncommitting") {
		t.Fatalf("host completion replenished credit: %v", err)
	}
	data = `{"requests":[],"max_noncommitting":0,"events":[` + receiveFalse + `,{"kind":"poll","progress":0,"control":"wouldBlock"}]}`
	result, err := trace.Check(p, []byte(data), trace.Options{})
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
	// Both votes reach the same send instruction. The source still needs
	// the test at the final branch, even though both arms return true.
	const shared = `resource buffer payload;
session ?Bool.?Bool.!Bool.end;
recv Bool as unused;
recv Bool as vote;
let saved = vote;
send true;
close;
release payload;
if saved { return true; } else { return true; }`
	const wait = `{"kind":"poll","progress":0,"control":"wouldBlock"}`
	for _, bit := range []bool{true, false} {
		reply := receiveFalse
		if bit {
			reply = receiveTrue
		}
		r, err := trace.Check(endpoint(t, shared), input(admit, receiveTrue, pendingValue, reply, wait), trace.Options{})
		if err != nil {
			t.Fatal(err)
		}
		if r.Position != 2 || len(r.Live) != 1 {
			t.Fatalf("vote %v reached address %d with loans %v", bit, r.Position, r.Live)
		}
		certificate := strings.TrimPrefix(r.Certificate, "import Proof\n")
		certificate = strings.ReplaceAll(certificate, "BranchCertificate", fmt.Sprintf("VoteSource%t", bit))
		certificate = strings.ReplaceAll(certificate, "BranchTraceCertificate", fmt.Sprintf("VoteTrace%t", bit))
		batch.WriteString(certificate)
		fmt.Fprintf(&batch, `
namespace Koto.VoteTrace%[1]t
example : checkpoint.env = [("saved",.bool %[1]t)] := by decide
example : Surface.infer VoteSource%[1]t.reserved checkpoint.program [] checkpoint.state = none := by decide
example (later : List BranchExecution.Event) (s : Sequence.State) :
    Surface.checkpoint checkpoint later s = Surface.checkpoint sourceStart (events ++ later) s :=
  source_checkpoint.append later s
example : Surface.Cut VoteSource%[1]t.slots VoteSource%[1]t.expected checkpoint finalState.lifetime
    ⟨VoteSource%[1]t.target,2⟩ := source_checkpoint.cut
def returnVote : Surface.Program := .send (.literal (.bool true))
  (.action .close (.action (.release ⟨.buffer,0⟩) (.pure (.var "saved"))))
example : Surface.infer VoteSource%[1]t.reserved returnVote (Surface.scope checkpoint.env)
    checkpoint.state = some VoteSource%[1]t.expected := by decide
example : acceptsEdit returnVote = %[1]t := by decide
example : acceptsEdit (.branch (.literal (.bool true)) checkpoint.program
    (.pure (.var "unused"))) = false := by decide
def returnTrue : Surface.Program := .send (.literal (.bool true))
  (.action .close (.action (.release ⟨.buffer,0⟩) (.pure (.literal (.bool true)))))
example : (Surface.edited checkpoint returnTrue).env = [] := by decide
example : Surface.Cut VoteSource%[1]t.slots VoteSource%[1]t.expected (Surface.edited checkpoint returnTrue)
    finalState.lifetime ⟨VoteSource%[1]t.target,2⟩ :=
  ((source_checkpoint.cut.edit_iff source_checkpoint.toLocal.checked).mp
    (show acceptsEdit returnTrue = true by decide)).2.2
end Koto.VoteTrace%[1]t
`, bit)
	}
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
		result, err := trace.Check(endpoint(t, tc.source), tc.data, trace.Options{})
		if err != nil {
			t.Fatalf("case %d: %v", i, err)
		}
		certificate := strings.TrimPrefix(result.Certificate, "import Proof\n")
		certificate = strings.ReplaceAll(certificate, "BranchCertificate", fmt.Sprintf("BranchSource%d", i))
		certificate = strings.ReplaceAll(certificate, "BranchTraceCertificate", fmt.Sprintf("BranchTrace%d", i))
		batch.WriteString(certificate)
		fmt.Fprintf(&batch, `
namespace Koto.BranchTrace%[1]d
example : Installed.drive (EndpointTarget.table BranchSource%[1]d.target) BranchSource%[1]d.slots
    0 events = some finalMachine.position := recorded.1
end Koto.BranchTrace%[1]d
`, i)
		final = result
	}
	// Slot 0 has retired and the caller keeps slot 2. Both arms release
	// the same two resources in opposite orders, using the original IDs.
	const mixed = `resource buffer first; resource buffer payload; resource fd kept; resource fd peer;
session ?Bool.end; release first; recv Bool as reply;
if reply { release payload; release peer; close; return reply; }
else { release peer; release payload; close; return reply; }`
	cut, err := trace.Check(endpoint(t, mixed), []byte(`{"requests":[],"events":[`+ok+`]}`), trace.Options{})
	if err != nil {
		t.Fatal(err)
	}
	batch.WriteString(strings.TrimPrefix(cut.Certificate, "import Proof\n"))
	batch.WriteString(`
namespace Koto.BranchTraceCertificate
example (alt : Installed.Slots) :
    Installed.SamePlans BranchCertificate.target finalMachine.position BranchCertificate.slots alt ↔
      alt 1 = .buffer ∧ alt 3 = .fd := by
  rw [release_kinds]
  simp [Installed.Covers, finalState, BranchCertificate.expected]
end Koto.BranchTraceCertificate
`)
	if _, err := verify.Check(t.Context(), batch.String()); err != nil {
		t.Fatal(err)
	}
	// Report an impossible terminal program counter while keeping the source
	// replay and its resource ledger intact. The graph replay must reject it.
	certificate := strings.Replace(final.Certificate, fmt.Sprintf("⟨%d, finalState.source.state⟩", final.Position), "⟨0, finalState.source.state⟩", 1)
	if _, err := verify.Check(t.Context(), certificate); err == nil || !strings.Contains(err.Error(), "machineExecute") || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected exact graph-position rejection, got %v", err)
	}
	pending, err := trace.Check(endpoint(t, releaseSource), input(admit), trace.Options{})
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
