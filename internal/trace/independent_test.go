// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"encoding/json"
	"os"
	"reflect"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
)

func TestIndependentRelease(t *testing.T) {
	r := roundRole(t)
	const release = `{"kind":"release","resource":"banner"}`
	const req = `{"requests":[{"token":7,"generation":1,"loans":["banner"]}],`
	polls := []string{ok, receiveFalse, ok, `{"kind":"poll","progress":0,"control":"wouldBlock"}`}
	record := func(actions []string, owner ...string) (trace.RoleResult, error) {
		input := req + `"events":[` + strings.Join(actions, ",") + `],"owner_events":[` + strings.Join(owner, ",") + "]}"
		return trace.CheckRole(r, []byte(input))
	}
	committed := append(slices.Clone(polls), ok)
	for _, tc := range []struct {
		owner []string
		want  string
	}{
		{[]string{admit, release, terminal}, "blocked by live request"},
		{[]string{admit, terminal}, "missing owner release"},
		{[]string{admit, terminal, release, release}, "extra owner release"},
		{[]string{admit, terminal, strings.Replace(release, "banner", "other", 1)}, "expected release"},
		{[]string{admit, terminal, release, admit}, "already issued"},
		{[]string{ok, release}, "poll"},
		{[]string{strings.Replace(release, "}", `,"progress":0}`, 1)}, "expected release"},
		{[]string{admit, strings.Replace(admit, "admit", "cancel", 1), release}, "blocked by live request"},
	} {
		if _, err := record(committed, tc.owner...); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("owner %v: got %v, want %s", tc.owner, err, tc.want)
		}
	}
	blocked, err := record(polls, admit)
	if err != nil || len(blocked.BlockedBy) != 1 || blocked.SourceDone {
		t.Fatalf("pending release: %+v %v", blocked, err)
	}
	done, err := record(committed, admit, terminal, release)
	if err != nil || !done.SourceDone || !slices.Equal(done.Retired, []string{"banner"}) {
		t.Fatalf("committed release: %+v %v", done, err)
	}
}

func TestIndependentOrders(t *testing.T) {
	r := roundRole(t)
	raw, err := os.ReadFile("../../examples/execution/independent.json")
	if err != nil {
		t.Fatal(err)
	}
	var split struct {
		Requests json.RawMessage
		Events   []json.RawMessage
		Owner    []json.RawMessage `json:"owner_events"`
	}
	if err := json.Unmarshal(raw, &split); err != nil {
		t.Fatal(err)
	}
	want, err := trace.CheckRole(r, raw)
	if err != nil || want.ServiceSpan == nil || *want.ServiceSpan != 5 || !want.SourceDone {
		t.Fatalf("independent execution: %+v %v", want, err)
	}
	want.Certificate, want.ServiceSpan = "", nil
	// Both histories end with the same release. Insert the four owner
	// events in every possible order among the other four polls.
	count := 0
	var merge func([]json.RawMessage, []json.RawMessage, []json.RawMessage)
	merge = func(prefix, worker, owner []json.RawMessage) {
		if len(worker) > 0 {
			merge(append(prefix, worker[0]), worker[1:], owner)
		}
		if len(owner) > 0 {
			merge(append(prefix, owner[0]), worker, owner[1:])
		}
		if len(worker)+len(owner) != 0 {
			return
		}
		count++
		events := append(prefix, split.Events[4])
		data, err := json.Marshal(map[string]any{"requests": split.Requests, "events": events})
		if err != nil {
			t.Fatal(err)
		}
		got, err := trace.CheckRole(r, data)
		got.Certificate = ""
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("order %s: %+v %v", data, got, err)
		}
	}
	merge(nil, split.Events[:4], split.Owner[:4])
	if count != 70 {
		t.Fatalf("checked %d orders", count)
	}
}

func TestIndependentIntervals(t *testing.T) {
	const source = `role Match {
  resource buffer first;
  resource fd second;
  session !Bool.?Bool.repeat;
  start Round();
  state Round() {
    send true;
    recv Bool as again;
    if again { become Round(); } else {
      close;
      release first;
      release second;
      return ();
    }
  }
}`
	r, err := lang.ReadRole("match.koto", []byte(source))
	if err != nil || r == nil {
		t.Fatalf("role: %v", err)
	}
	const first = `{"kind":"release","resource":"first"}`
	const second = `{"kind":"release","resource":"second"}`
	const more = `{"kind":"poll","control":"errMore","progress":1}`
	const fail = `{"kind":"poll","control":"fail","progress":0,"error":23}`
	const req = `{"requests":[{"token":7,"generation":1,"loans":["second"]}],`
	record := func(polls, owner []string) string {
		return req + `"events":[` + strings.Join(polls, ",") + `],"owner_events":[` + strings.Join(owner, ",") + "]}"
	}
	polls := []string{ok, receiveFalse, ok, more, fail, ok, ok}
	owner := []string{first, admit, terminal, second}
	for _, tc := range []struct {
		input string
		span  int
	}{
		{record(nil, nil), 0},
		{record([]string{ok}, nil), 1},
		{record(nil, []string{admit, terminal}), 2},
		{record(polls, owner), 9}, // max(5,0) + 1 + max(0,2) + 1
	} {
		got, err := trace.CheckRole(r, []byte(tc.input))
		if err != nil || got.ServiceSpan == nil || *got.ServiceSpan != tc.span {
			t.Fatalf("want span %d, got %+v %v", tc.span, got, err)
		}
	}
	for _, input := range []string{
		record(polls, []string{second, first}),
		record([]string{admit}, nil),
		record(polls, []string{first, admit, second, terminal}),
		strings.Replace(record(nil, nil), `"owner_events":[]`, `"owner_events":null`, 1),
		strings.Replace(record(nil, nil), `"events":[]`, `"events":[],"captures":[]`, 1),
	} {
		if _, err := trace.CheckRole(r, []byte(input)); err == nil {
			t.Errorf("accepted %s", input)
		}
	}
}

func TestIndependentFrame(t *testing.T) {
	role := roundRole(t)
	const header = `{"requests":[{"token":7,"generation":1,"loans":["banner"]}],
		"frame_slot":{"token":7,"resource":"banner","blocks_per_send":2,"returned_blocks":[0,0,0,2]},
		"events":[` + ok + "," + receiveFalse + "," + ok + `],"owner_events":[`
	input := header + admit + "," + terminal + "]}"
	got, err := trace.CheckRole(role, []byte(input))
	if err != nil || got.Frame == nil || got.Frame.Returned != 1 || len(got.Live) != 0 || got.Next != 9 {
		t.Fatalf("provider at cut: %+v %v", got, err)
	}
	for _, bad := range []string{
		header + admit + "]}", header + "]}",
		strings.Replace(input, "0,0,0,2", "0,0,0", 1),
		strings.Replace(input, "0,0,0,2", "0,0,0,0", 1),
		strings.Replace(input, "0,0,0,2", "2,2,2,2", 1),
		strings.Replace(input, "0,0,0,2", "0,0,0,1", 1),
	} {
		if _, err := trace.CheckRole(role, []byte(bad)); err == nil {
			t.Errorf("accepted %s", bad)
		}
	}
}
