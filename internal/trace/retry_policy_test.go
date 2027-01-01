// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"encoding/json"
	"fmt"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/trace"
)

func TestRetryPolicyInputs(t *testing.T) {
	ep := endpoint(t, releaseSource)
	const cut = `{"requests":[],"events":[],"max_noncommitting":0,"cutover":[]}`
	const empty = `{"entry":0,"states":[[]]}`
	check := func(events, proposal, diagnostic string) {
		t.Helper()
		result, err := trace.Check(ep, []byte(events), trace.Options{RetryPolicy: []byte(proposal)})
		if diagnostic == "" {
			if err != nil || result.Certificate == "" {
				t.Fatalf("valid input: %v", err)
			}
		} else if err == nil || !strings.Contains(err.Error(), diagnostic) || result.Certificate != "" {
			t.Fatalf("proposal %s: want %q, got %v", proposal, diagnostic, err)
		}
	}
	check(cut, empty, "")
	check(cut, `{"states":[[[0,0]]],"\u0065ntry":0}`, "")
	check(cut, `{"entry":0,"states":[[]],"\u0065ntry":0}`, `duplicate field at "/entry"`)
	check(cut, `{"Entry":0,"states":[[]]}`, `unknown field at "/Entry"`)
	check(cut, `{"entry":0,"states":[[],[[1,null]]]}`, `unexpected null at "/states/1/0/1"`)
	check(cut, `{"entry":0,"states":[[[1,3]]]}`, "target 3")
	for _, malformed := range []string{
		"", "null", "{}", empty + "{}", `{"entry":0,"states":[]}`, `{"entry":-1,"states":[[]]}`,
		`{"entry":null,"states":[[]]}`, `{"entry":1,"states":[[]]}`, `{"entry":0,"States":[[]]}`,
		`{"entry":0,"states":[null]}`, `{"entry":0,"states":[[[1,0,0]]]}`,
		`{"entry":0,"states":[[[1]]]}`, `{"entry":0,"states":[[[1,-1]]]}`, `{"entry":0,"states":[[[1,1]]]}`,
		`{"entry":0,"states":[[[null,0]]]}`, `{"entry":0,"states":[[[0,null]]]}`, `{"entry":0,"states":[[[-1,0]]]}`,
		`{"entry":0,"entry":0,"states":[[]]}`, `{"entry":0,"states":[[]],"extra":0}`,
	} {
		check(cut, malformed, "retry policy")
	}
	check(`{"requests":[],"events":[],"cutover":[]}`, empty, "requires cutover and max_noncommitting")
	check(`{"requests":[],"events":[],"max_noncommitting":0}`, empty, "requires cutover and max_noncommitting")
	check(`{"requests":[],"events":[{"kind":"poll","control":"wouldBlock","progress":0}],"max_noncommitting":0,"cutover":[]}`,
		empty, "exceeds max_noncommitting")
}

func TestRetryWitnessAgainstTwoStateReachability(t *testing.T) {
	ep := endpoint(t, releaseSource)
	// Enumerate all directed unit-cost graphs, including parallel edges of
	// different costs. Two waits in two states imply a reachable positive cycle.
	for mask := range 256 {
		rows := [2][][2]int{{}, {}}
		for x := range 2 {
			for y := range 2 {
				for cost := range 2 {
					if mask&(1<<(4*x+2*y+cost)) != 0 {
						rows[x] = append(rows[x], [2]int{cost, y})
					}
				}
			}
		}
		for x := range 2 {
			seen := [2][3]bool{}
			seen[x][0] = true
			states := [][2]int{{x, 0}}
			maximum := 0
			for i := 0; i < len(states); i++ {
				at, used := states[i][0], states[i][1]
				for _, edge := range rows[at] {
					y, cost := edge[1], min(2, used+edge[0])
					if !seen[y][cost] {
						seen[y][cost] = true
						maximum = max(maximum, cost)
						states = append(states, [2]int{y, cost})
					}
				}
			}
			proposal, err := json.Marshal(map[string]any{"entry": x, "states": rows})
			if err != nil {
				t.Fatal(err)
			}
			for credit := range 3 {
				events := fmt.Sprintf(`{"requests":[],"events":[],"max_noncommitting":%d,"cutover":[]}`, credit)
				result, err := trace.Check(ep, []byte(events), trace.Options{RetryPolicy: proposal})
				if err != nil {
					t.Fatal(err)
				}
				const definition = "def counterexample : RetryWitness.Evidence 2 := "
				finite := strings.Contains(result.Certificate, definition+".path ")
				cycle := strings.Contains(result.Certificate, definition+".cycle ")
				if finite != (maximum < 2 && maximum > credit) || cycle != (maximum == 2) {
					t.Fatalf("graph %s credit %d: oracle maximum %d, path %t cycle %t", proposal, credit, maximum, finite, cycle)
				}
			}
		}
	}
}
