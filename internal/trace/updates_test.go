// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
)

func TestUpdatePopulation(t *testing.T) {
	read := func(name string) []byte {
		t.Helper()
		b, err := os.ReadFile("../../examples/ports/testdata/score" + name)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	src, events, spec := read(".koto"), read("-events.json"), read("-updates.json")
	p, err := lang.ReadProtocol("-", src)
	if err != nil {
		t.Fatal(err)
	}
	r, err := trace.CheckPortUpdates(p, src, events, spec)
	if err != nil || len(r.Live) != 3 || r.Worker != 1 || r.Position != 5 || r.RetriesLeft != 0 {
		t.Fatal(err, r.Live, r.Worker, r.Position, r.RetriesLeft)
	}
	for _, tc := range []struct{ from, to, want string }{
		{`"tags": 2`, `"tags": 0`, "positive tags"},
		{`"tags": 2`, `"tags": 1, "tags": 2`, "/tags"},
		{`"tags": 2`, `"tags": 1, "other": true`, "unknown field"},
		{`[0]`, `[null]`, `unexpected null at "/turns/0/inputs/0"`},
		{`[0]`, `[0,1]`, "received ranks"},
		{`[0]`, `[6]`, "outside receive"},
		{`[1]`, `[0]`, "repeats"},
		{`,"kept":0`, "", "needs kept"},
		{`"kept":0`, `"kept":null`, `unexpected null at "/turns/0/kept"`},
		{",\n    " + `{"inputs":[5],"kept":0}`, "", "omit the recorded"},
		{`"generation":1`, `"generation":2`, "per live request"},
		{`"token":1`, `"token":2`, "per live request"},
		{`"symbols":6`, `"symbols":0`, "positive packet"},
		{",\n    " + `{"token":3,"generation":1,"symbols":2}`, "", "missing packet"},
	} {
		raw := strings.Replace(string(spec), tc.from, tc.to, 1)
		if _, err := trace.CheckPortUpdates(p, src, events, []byte(raw)); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("replace %s with %s: want %q, got %v", tc.from, tc.to, tc.want, err)
		}
	}
}
