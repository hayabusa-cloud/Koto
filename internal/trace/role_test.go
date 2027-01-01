// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"os"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
)

func roundRole(t *testing.T) *lang.Role {
	t.Helper()
	name := "../../examples/execution/round.koto"
	src, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	r, err := lang.ReadRole(name, src)
	if err != nil || r == nil {
		t.Fatalf("role: %v", err)
	}
	return r
}

func TestCompactRoleLocation(t *testing.T) {
	const src = `role Echo {
  session ?Bool.!Bool.repeat;
  start Wait();
  state Wait() {
    recv Bool as vote;
    if vote {
      send true;
      become Wait();
    } else {
      send true;
      become Wait();
    }
  }
}`
	full, err := lang.ReadRole("vote.koto", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	role, err := lang.ReadRole("vote.kir", lang.EncodeImage(src, full.Compact().Code))
	if err != nil || len(role.Code) != 2 {
		t.Fatalf("expected one shared send: %v", err)
	}
	for bit, line := range map[string]string{"false": "10:7", "true": "7:7"} {
		data := `{"requests":[],"offers":[7,5,4],"events":[
		  {"kind":"poll","progress":1,"control":"ok","value":` + bit + `},
		  {"kind":"poll","progress":0,"control":"wouldBlock"},
		  {"kind":"poll","progress":1,"control":"ok"}]}`
		_, err := trace.CheckRole(role, []byte(data))
		if err == nil || !strings.Contains(err.Error(), "position 1 offers 5") ||
			!strings.Contains(err.Error(), "embedded source "+line) {
			t.Errorf("vote %s: want compact address 1 at %s, got %v", bit, line, err)
		}
	}
}

func TestFrameSlot(t *testing.T) {
	role := roundRole(t)
	raw, err := os.ReadFile("../../examples/execution/frame.json")
	if err != nil {
		t.Fatal(err)
	}
	const admit = `{"kind": "admit", "token": 7, "generation": 1},`
	const zero = `[0, 0, 0, 0, 0]`
	const terminal = `,{"kind":"cqe","token":7,"generation":1,"more":false}`
	waiting := string(raw)
	settled := strings.Replace(strings.Replace(waiting, zero, "[0,0,0,0,2]", 1), "wouldBlock\"}", "wouldBlock\"}"+terminal, 1)
	for _, tc := range []struct {
		input    string
		returned uint64
	}{
		{waiting, 0},
		{settled, 1},
	} {
		got, err := trace.CheckRole(role, []byte(tc.input))
		if err != nil || got.Frame == nil || got.Frame.Accepted != 1 || got.Frame.Returned != tc.returned ||
			got.Next != 9 || len(got.BlockedBy) != 1-int(tc.returned) {
			t.Fatalf("want %d returns, got frame %+v blockers %v err %v", tc.returned, got.Frame, got.BlockedBy, err)
		}
	}
	for _, tc := range []struct {
		input, from, to string
	}{
		{waiting, admit, ""},
		{waiting, `["banner"]`, "[]"},
		{waiting, zero, "[0,0,0,0]"},
		{waiting, zero, "[0,0,0,0,1]"},
		{waiting, zero, "[0,0,0,0,2]"},
		{waiting, zero, "[0,0,0,0,4]"},
		{settled, "[0,0,0,0,2]", "[0,0,0,2,2]"},
		{settled, "[0,0,0,0,2]", zero},
		{settled, "[0,0,0,0,2]", "[0,0,0,0,18446744073709551615]"},
	} {
		altered := strings.Replace(tc.input, tc.from, tc.to, 1)
		if _, err := trace.CheckRole(role, []byte(altered)); err == nil || !strings.Contains(err.Error(), "frame slot") {
			t.Fatalf("expected slot rejection after replacing %s with %s, got %v", tc.from, tc.to, err)
		}
	}
}

func TestRoleTrace(t *testing.T) {
	r := roundRole(t)
	raw, err := os.ReadFile("../../examples/execution/round.json")
	if err != nil {
		t.Fatal(err)
	}
	result, err := trace.CheckRole(r, raw)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(result.Certificate, "theorem decomposition ") ||
		!strings.Contains(result.Certificate, "theorem kernel_execution ") {
		t.Fatal("missing control and ownership proof for the recorded role")
	}
	key := trace.Key{Token: 7, Generation: 1}
	if result.SourceDone || result.Next != 9 || !slices.Equal(result.Held, []string{"banner"}) ||
		!slices.Equal(result.BlockedBy, []trace.Key{key}) || !slices.Equal(result.Live, result.BlockedBy) ||
		result.Remaining == nil || *result.Remaining != 0 {
		t.Fatalf("unexpected cut: %+v", result)
	}
	for _, tc := range []struct{ from, to, want string }{
		{`7, 4, 7`, `7, 5, 7`, "offers 4, recorded 5"},
		{`8, 9]`, `8]`, "missing offer"},
		{`8, 9]`, `8, 9, 9]`, "extra offer"},
		{`"max_noncommitting": 1`, `"max_noncommitting": 0`, "exceeds max_noncommitting"},
		{`"value": true`, `"value": false`, "offers 8"},
		{`"events":`, `"events": [], "events":`, "duplicate field"},
		{`"kind": "cqe"`, `"kind": "cqe", "capture": 0`, "capture requires"},
	} {
		_, err := trace.CheckRole(r, []byte(strings.Replace(string(raw), tc.from, tc.to, 1)))
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: %v, want %s", tc.to, err, tc.want)
		}
	}
}

func TestRoleOfferBeforeReply(t *testing.T) {
	r := roundRole(t)
	const wait = `{"kind":"poll","progress":0,"control":"wouldBlock"}`
	for _, tc := range []struct {
		offers, owner string
		events        []string
		want, at      string
	}{
		{"[7]", "", []string{receiveTrue}, "position 0 offers 5, recorded 7", "round.koto:6:5"},
		{"[5,7,4]", "", []string{ok, wait, ok}, "position 1 offers 7, recorded 4", "round.koto:7:5"},
		{"[5,7,7]", "", []string{ok, receiveFalse, receiveTrue}, "offers 8, recorded 7", "round.koto:11:7"},
		{"[5,7,8,4]", `,"owner_events":[]`, []string{ok, receiveFalse, ok, ok}, "offers 9, recorded 4", "round.koto:12:7"},
		{"[5]", "", []string{ok, ok}, "missing offer for poll 2", "round.koto:7:5"},
	} {
		data := `{"requests":[],"events":[` + strings.Join(tc.events, ",") + `],"offers":` + tc.offers + tc.owner + "}"
		_, err := trace.CheckRole(r, []byte(data))
		if err == nil || !strings.Contains(err.Error(), tc.want) || !strings.Contains(err.Error(), tc.at) {
			t.Errorf("offers %s: got %v, want %q at %s", tc.offers, err, tc.want, tc.at)
		}
	}
}

func TestServiceOfferInImage(t *testing.T) {
	const src = `role Echo {
  type Turn = (reply: Bool, next: Bool);
  fn echo(held: Bool, input: Bool): Turn = Turn(input, held);
  serve(false, echo);
}`
	r, err := lang.ReadRole("echo.koto", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	image, err := lang.ReadRole("echo.kir", lang.EncodeImage(src, r.Code))
	if err != nil {
		t.Fatal(err)
	}
	data := `{"requests":[],"events":[` + receiveTrue + "," + ok + `],"offers":[7,4]}`
	_, err = trace.CheckMember(image, []byte(data), 0)
	if err == nil || !strings.Contains(err.Error(), "send true at echo.kir (embedded source 4:3)") {
		t.Fatalf("expected the specialized reply at the serve statement, got %v", err)
	}
}

func TestRoleSettlement(t *testing.T) {
	full := roundRole(t)
	t.Run("expanded", func(t *testing.T) { checkSettlement(t, full) })
	t.Run("compact", func(t *testing.T) { checkSettlement(t, full.Compact()) })
}

func checkSettlement(t *testing.T, r *lang.Role) {
	const header = `{"requests":[{"token":7,"generation":1,"loans":["banner"]},{"token":7,"generation":2,"loans":["banner"]}],"events":[`
	run := func(es ...string) (trace.RoleResult, error) {
		return trace.CheckRole(r, []byte(header+strings.Join(es, ",")+"]}"))
	}
	const again = `{"kind":"admit","token":7,"generation":2}`
	const result = `{"kind":"result","token":7,"generation":1}`
	const cancel = `{"kind":"cancel","token":7,"generation":1}`
	const more = `{"kind":"cqe","token":7,"generation":1,"more":true}`
	const second = `{"kind":"cqe","token":7,"generation":2,"more":false}`
	es := []string{admit, ok, receiveTrue, result, cancel, more, again, ok, receiveFalse, ok}
	for _, step := range []string{"", terminal, second} {
		prefix := slices.Clone(es)
		if step != "" {
			prefix = append(prefix, step)
		}
		if _, err := run(append(prefix, ok)...); err == nil || !strings.Contains(err.Error(), "round.koto:12:7 blocked by live request") {
			t.Fatalf("premature release after %s: %v", step, err)
		}
	}
	es = append(es, second, terminal, ok)
	done, err := run(es...)
	if err != nil || !done.SourceDone || done.Next != 0 || r.Code[done.Position].Kind != "return" ||
		len(done.Live)+len(done.Held) != 0 || !slices.Equal(done.Retired, []string{"banner"}) {
		t.Fatalf("drained: %+v %v", done, err)
	}
	for _, extra := range []string{ok, admit, terminal} {
		if _, err := run(append(es, extra)...); err == nil {
			t.Errorf("accepted %s after return", extra)
		}
	}
}

func TestRoleRepeatedPending(t *testing.T) {
	r := roundRole(t)
	es := []string{ok, pendingValue, `{"kind":"poll","progress":1,"control":"errMore","value":false}`,
		`{"kind":"poll","progress":0,"control":"fail","error":5}`, receiveTrue}
	for range 256 {
		es = append(es, ok, receiveTrue)
	}
	report, err := trace.CheckRole(r, []byte(`{"requests":[],"events":[`+strings.Join(es, ",")+"]}"))
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(report.Offers[:6], []int{5, 7, 7, 7, 7, 4}) || report.Next != 4 || report.SourceDone {
		t.Errorf("first offers %v, next %d", report.Offers[:6], report.Next)
	}
}
