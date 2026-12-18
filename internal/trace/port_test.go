// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"encoding/json"
	"os"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
)

func TestPortRequestIdentity(t *testing.T) {
	p, err := lang.ReadProtocol("-", []byte("protocol Turn { resource buffer frame; close; release frame; return (); }"))
	if err != nil {
		t.Fatal(err)
	}
	// A declaration must be valid even before the first admission.
	for _, tc := range []struct {
		fields string
		valid  bool
	}{
		{`"token":0,"generation":1`, false},
		{`"token":7,"generation":0`, false},
		{`"generation":1`, false},
		{`"token":7`, false},
		{`"token":18446744073709551615,"generation":1`, true},
	} {
		data := []byte(`{"requests":[{` + tc.fields + `,"loans":["frame"]}],"events":[]}`)
		var history trace.PortHistory
		if err := json.Unmarshal(data, &history); err != nil {
			t.Fatal(err)
		}
		_, localErr := trace.CheckPort(p, []byte(p.Source), data)
		_, linkedErr := history.ReplayLinked(p, 0)
		if (localErr == nil) != tc.valid || (linkedErr == nil) != tc.valid {
			t.Errorf("request {%s}: want valid=%t, local=%v, linked=%v", tc.fields, tc.valid, localErr, linkedErr)
		}
	}
}

func TestPortReleaseBorrowers(t *testing.T) {
	p, err := lang.ReadProtocol("-", []byte("protocol Turn { resource buffer frame; close; release frame; return (); }"))
	if err != nil {
		t.Fatal(err)
	}
	log := `{"requests":[{"token":7,"generation":1,"loans":["frame"]},{"token":7,"generation":2,"loans":["frame"]}],
		"events":[{"kind":"admit","token":7,"generation":1},{"kind":"admit","token":7,"generation":2},
		{"kind":"poll","worker":0,"control":"ok","progress":0},
		{"kind":"cqe","token":7,"generation":2,"more":true}`
	check := func(want ...trace.Key) {
		t.Helper()
		r, err := trace.CheckPort(p, []byte(p.Source), []byte(log+`]}`))
		if err != nil || !slices.Equal(r.BlockedBy, want) {
			t.Fatalf("release blocked by %v, want %v, err=%v", r.BlockedBy, want, err)
		}
	}
	check(trace.Key{Token: 7, Generation: 2}, trace.Key{Token: 7, Generation: 1})
	log += `,{"kind":"cqe","token":7,"generation":1,"more":false}`
	check(trace.Key{Token: 7, Generation: 2})
	log += `,{"kind":"cqe","token":7,"generation":2,"more":false}`
	check()
}

func portExample(t *testing.T, file string) []byte {
	t.Helper()
	b, err := os.ReadFile("../../examples/ports/" + file)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func TestPortExit(t *testing.T) {
	source := portExample(t, "exit.koto")
	p, err := lang.ReadProtocol("-", source)
	if err != nil {
		t.Fatal(err)
	}
	closed := portExample(t, "exit-closed.json")
	var history struct {
		trace.PortHistory
		Limit uint32 `json:"max_noncommitting"`
	}
	if err := json.Unmarshal(closed, &history); err != nil {
		t.Fatal(err)
	}
	withRanks := func(seen, pending, sent *uint32) []byte {
		t.Helper()
		history.Events[0].Value = seen
		history.Events[1].Value = pending
		history.Events[3].Value = sent
		data, err := json.Marshal(history)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	zero, one, two := new(uint32(0)), new(uint32(1)), new(uint32(2))
	// With east open, both the observation and the route have rank zero.
	for want, data := range [][]byte{withRanks(zero, nil, zero), closed} {
		r, err := trace.CheckPort(p, source, data)
		if err != nil || r.Worker != 1 || r.Polls != 4 || r.Returned == nil || *r.Returned != uint32(want) {
			t.Fatalf("expected route %d after handoff, worker=%d polls=%d result=%v err=%v", want, r.Worker, r.Polls, r.Returned, err)
		}
	}
	for _, tc := range []struct {
		data []byte
		want string
	}{
		{withRanks(nil, nil, one), "event 0: recv Bool: missing rank"},
		{withRanks(two, nil, one), "event 0: recv Bool: rank 2 outside [0, 2)"},
		{withRanks(one, one, one), "event 1: send: wouldBlock cannot carry a rank"},
		{withRanks(one, nil, two), "event 3: send Route: expected rank 1 (North), got rank 2 (West)"},
	} {
		if _, err := trace.CheckPort(p, source, tc.data); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("expected %q, got %v", tc.want, err)
		}
	}
}

func TestWorkerAndLoan(t *testing.T) {
	source := portExample(t, "player.koto")
	p, err := lang.ReadProtocol("-", source)
	if err != nil {
		t.Fatal(err)
	}
	history := string(portExample(t, "history.json"))
	r, err := trace.CheckPort(p, source, []byte(history))
	if err != nil || r.Worker != 1 || r.Position != 5 || *r.Returned != 2 || *r.Allowance != 10 || *r.Balance != 0 || r.Polls != 6 {
		t.Fatal(err, r)
	}
	for _, tc := range [][2]string{
		{`"worker":1`, `"worker":0`},
		{`"owner":0`, `"owner":1`},
		{`"more":false`, `"more":true`},
		{`"value":6`, `"value":5`},
		{`"value":2`, `"value":3`},
		{`"control":"wouldBlock"`, `"control":"ok"`},
		{`"max_noncommitting": 1`, `"max_noncommitting": 0`},
		{`"owner":0},`, `"owner":0},{"kind":"poll","worker":1,"progress":0,"control":"wouldBlock"},`},
		{`"kind":"cqe","token":7,"generation":1`, `"kind":"cqe","token":7,"generation":2`},
	} {
		bad := strings.Replace(history, tc[0], tc[1], 1)
		if _, err := trace.CheckPort(p, source, []byte(bad)); err == nil || bad == history {
			t.Fatal(tc)
		}
	}
	cut := strings.Split(history, `,`+"\n"+`    {"kind":"cqe"`)[0] + "]}"
	r, err = trace.CheckPort(p, source, []byte(cut))
	if err != nil || r.Worker != 1 || len(r.Live) != 1 || len(r.Held) != 1 || r.Returned != nil || *r.Balance != 5 {
		t.Fatal(err, r)
	}
}
