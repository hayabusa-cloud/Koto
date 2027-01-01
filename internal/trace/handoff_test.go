// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"os"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/trace"
)

func TestJointPopulation(t *testing.T) {
	const path = "../../examples/ports/testdata/handoff.json"
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if _, files, err := trace.Handoff(t.Context(), path, data); err != nil || len(files) != 5 {
		t.Fatal(files, err)
	}
	for _, tc := range []struct{ from, to, want string }{
		{"koto/handoff/1", "other", "koto/handoff/1"},
		{`"target"`, `"targeted"`, "unknown field"},
		{`"target"`, `"target":[],"target"`, "/ports/0/target"},
		{`"known":`, `"stored":null,"known":`, `unexpected null at "/ports/0/stored"`},
		{"score.koto", "/score.koto", "local"},
		{"[[0],[0]]", "[[null],[0]]", `unexpected null at "/turns/0/0/0"`},
		{"[[1],[2]]", "[[1]]", "one input list per port"},
		{"[[1],[2]]", "[[1],null]", `unexpected null at "/turns/1/1"`},
		{"[[1],[2]]", "[[1],[]]", "list of 1 received ranks"},
		{"[[1],[2]]", "[[1],[6]]", "outside receive"},
		{"[[1],[2]]", "[[0],[0]]", "repeats a joint input"},
		{`"turns":`, `"pending":[{"turn":[[5],[5]]}],"turns":`, "wire symbol"},
		{`"turns":`, `"pending":[{"turn":[[1]],"symbol":0}],"turns":`, "one input list per port"},
		{`"turns":`, `"pending":[{"turn":[[6],[0]],"symbol":0}],"turns":`, "outside receive"},
		{`"turns":`, `"pending":[{"turn":[[1],[0]],"symbol":-1}],"turns":`, "uint32"},
		{`"turns":`, `"pending":[],"traffic":{"messages":[],"events":[]},"turns":`, "either pending or traffic"},
		{`"turns":`, `"traffic":{"messages":[]},"turns":`, "messages and events"},
		{`"turns":`, `"traffic":{"messages":[],"events":[{}]},"turns":`, "exactly one"},
		{`"turns":`, `"traffic":{"messages":[],"events":[{"send":0,"retire":[]}]},"turns":`, "exactly one"},
		{`"turns":`, `"traffic":{"messages":[],"events":[{"send":0}]},"turns":`, "unknown message"},
		{`"turns":`, `"traffic":{"messages":[],"events":[{"retire":[0]}]},"turns":`, "unknown message"},
		{`"turns":`, `"traffic":{"messages":[{"turn":[[2],[3]],"symbol":0}],"events":[{"send":0},{"retire":[null]}]},"turns":`, `unexpected null at "/traffic/events/1/retire/0"`},
		{`"turns":`, `"traffic":{"messages":[{"turn":[[2],[3]]}],"events":[]},"turns":`, "wire symbol"},
		{`"turns":`, `"traffic":{"messages":[{"turn":[[6],[3]],"symbol":0}],"events":[{"send":0},{"retire":[0]}]},"turns":`, "outside receive"},
		{`"turns":`, `"traffic":{"messages":[{"turn":[[2],[3]],"symbol":0}],"events":[{"retire":[0]},{"send":0}]},"turns":`, "distinct earlier send"},
		{`"turns":`, `"traffic":{"messages":[],"reports":[[]],"events":[]},"turns":`, "no candidate messages"},
		{`"turns":`, `"traffic":{"messages":[],"reports":[[1]],"events":[]},"turns":`, "unknown message"},
		{`"turns":`, `"traffic":{"messages":[{"turn":[[2],[3]],"symbol":0}],"reports":[],"events":[{"send":0},{"retire":[0]}]},"turns":`, "missing from reports"},
		{`"turns":`, `"traffic":{"messages":[],"additional_reports":[[0]],"events":[]},"turns":`, "additional_reports requires reports"},
		{`"turns":`, `"traffic":{"messages":[],"reports":[],"additional_reports":[[0]],"events":[]},"turns":`, "unknown message"},
		{`"turns":`, `"traffic":{"messages":[{"turn":[[2],[3]],"symbol":0}],"reports":[],"additional_reports":[[0]],"events":[{"send":0},{"retire":[0]}]},"turns":`, "missing from reports"},
		// A pending delivery does not make the recorded turn a fresh input.
		{"[[5],[5]]\n  ]", "[[3],[1]]],\"pending\":[{\"turn\":[[5],[5]],\"symbol\":0}]", "omit the recorded joint input"},
		// Both local columns still contain the recorded input 5.
		{"[[5],[5]]", "[[5],[0]],[[0],[5]]", "omit the recorded joint input"},
		{`"token":2`, `"token":1`, "distinct live requests"},
		{`"generation":1`, `"generation":2`, "distinct live requests"},
	} {
		bad := strings.Replace(string(data), tc.from, tc.to, 1)
		if _, _, err := trace.Handoff(t.Context(), path, []byte(bad)); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("replace %s with %s: want %q, got %v", tc.from, tc.to, tc.want, err)
		}
	}
}
