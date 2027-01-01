// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"fmt"
	"path/filepath"
	"reflect"
	"slices"
	"testing"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/trace"
)

// A court can lend its spare without losing any play while the player's
// frame is busy. Once that frame settles, the spare matters in round four.
func TestPortRelinquishment(t *testing.T) {
	dir := t.TempDir()
	pair, history := filepath.Join(dir, "pair.json"), filepath.Join(dir, "calls.json")
	writeLog(t, pair, `{"format":"koto/link/1","roles":[
		{"name":"player","source":"player.koto","peers":["court","court"]},
		{"name":"court","source":"court.koto","peers":["player","player","viewer"]},
		{"name":"viewer","source":"viewer.koto","peers":["court"]}]}`)
	writeLog(t, filepath.Join(dir, "player.koto"), "protocol Player { resource buffer frame; send true using frame; delegate frame; close; return (); }")
	writeLog(t, filepath.Join(dir, "court.koto"), "protocol Court { resource buffer spare; recv Bool as x; accept buffer packet; release spare; send x using packet; close; release packet; return (); }")
	writeLog(t, filepath.Join(dir, "viewer.koto"), "protocol Viewer { recv Bool as y; close; return y; }")
	plan, _, err := link.PreparePortCut(pair, "", 0)
	if err != nil {
		t.Fatal(err)
	}
	const admit = `{"kind":"admit","token":7,"generation":1}`
	cut := func(frame, spare string) *link.PortCut {
		t.Helper()
		writeLog(t, history, fmt.Sprintf(`{"format":"koto/port-calls/1","manifest_sha256":%q,"roles":[
			{"name":"player","source_sha256":%q,"requests":[{"token":7,"generation":1,"loans":["frame"]}],"events":[%s]},
			{"name":"court","source_sha256":%q,"requests":[{"token":7,"generation":1,"loans":["spare"]}],"events":[%s]},
			{"name":"viewer","source_sha256":%q,"events":[]}]}`,
			plan.ManifestSHA256, plan.Sources["player"], frame, plan.Sources["court"], spare, plan.Sources["viewer"]))
		report, _, err := link.PreparePortCut(pair, history, 0)
		if err != nil {
			t.Fatal(err)
		}
		return report.Execution
	}
	settled := admit + `,{"kind":"cqe","token":7,"generation":1,"more":false}`
	blocked, both := cut(admit, ""), cut(admit, admit)
	free, limited := cut(settled, ""), cut(settled, admit)
	if len(free.Held) != 2 || free.Held[0].RelinquishRound != 2 || free.Held[1].RelinquishRound != 4 {
		t.Fatalf("unexpected rounds for player and court: %+v", free.Held)
	}
	if blocked.Held[1].RelinquishRound != 0 || !reflect.DeepEqual(blocked.Rounds, both.Rounds) {
		t.Fatalf("spare behind a blocked acceptance: %+v vs %+v", blocked.Rounds, both.Rounds)
	}
	if len(limited.Rounds) != 3 || !reflect.DeepEqual(free.Rounds[:3], limited.Rounds) ||
		!slices.Equal(free.Rounds[3], []string{"court"}) {
		t.Fatalf("first lost call should be the court's release: %v vs %v", free.Rounds, limited.Rounds)
	}
}

// The same first call and the same live request can leave the *next*
// exchange possible in one match and impossible in the other.
func TestLoanBeyondFirstRound(t *testing.T) {
	dir := t.TempDir()
	pair, history := filepath.Join(dir, "pair.json"), filepath.Join(dir, "history.json")
	writeLog(t, pair, `{"format":"koto/link/1","roles":[
		{"name":"a","source":"a.koto","peers":["b","b"]},
		{"name":"b","source":"b.koto","peers":["a","a","c"]},
		{"name":"c","source":"c.koto","peers":["b"]}]}`)
	writeLog(t, filepath.Join(dir, "a.koto"), "protocol A { resource buffer frame; resource buffer spare; send true using frame; delegate frame; close; release spare; return (); }")
	writeLog(t, filepath.Join(dir, "b.koto"), "protocol B { recv Bool as x; accept buffer packet; send x using packet; close; release packet; return (); }")
	writeLog(t, filepath.Join(dir, "c.koto"), "protocol C { recv Bool as y; close; return y; }")
	plan, _, err := link.PreparePortCut(pair, "", 0)
	if err != nil {
		t.Fatal(err)
	}
	var first []link.NextCommit
	for _, tc := range []struct {
		slot string
		at   int
		want [][]string
	}{
		{"frame", 1, [][]string{{"a"}, {"b"}}},
		{"spare", 3, [][]string{{"a"}, {"a", "b"}, {"a", "b"}, {"b"}, {"b", "c"}, {"b", "c"}}},
	} {
		writeLog(t, history, fmt.Sprintf(`{"format":"koto/port-calls/1","manifest_sha256":%q,"roles":[
			{"name":"a","source_sha256":%q,"requests":[{"token":7,"generation":1,"loans":[%q]}],
			 "events":[{"kind":"admit","token":7,"generation":1}]},
			{"name":"b","source_sha256":%q,"events":[]},
			{"name":"c","source_sha256":%q,"events":[]}]}`,
			plan.ManifestSHA256, plan.Sources["a"], tc.slot, plan.Sources["b"], plan.Sources["c"]))
		got, _, err := link.PreparePortCut(pair, history, 0)
		if err != nil {
			t.Fatal(err)
		}
		x := got.Execution
		if !reflect.DeepEqual(x.Rounds, tc.want) || len(x.LoanLimits) != 1 || x.LoanLimits[0].Position != tc.at {
			t.Fatalf("%s: %v with limits %v", tc.slot, x.Rounds, x.LoanLimits)
		}
		if first != nil && !reflect.DeepEqual(first, x.Next) {
			t.Fatalf("immediate choices changed: %v and %v", first, x.Next)
		}
		first = x.Next
	}
}

// Explore all nonempty subsets of legal commits from the two player
// words. Compute possibilities from actual successful history lengths,
// without using the generated plan or the linker's readiness fields.
func checkRounds(t *testing.T, cut *link.PortCut, p, q int) {
	t.Helper()
	type point struct{ player, court int }
	start := point{[11]int{0, 1, 1, 2, 2, 2, 2, 2, 3, 4, 5}[p], [8]int{0, 1, 1, 2, 2, 3, 4, 5}[q]}
	borrowed := p >= 2 && p < 7
	if borrowed {
		if len(cut.LoanLimits) != 1 || cut.LoanLimits[0].Occurrence != (link.Occurrence{Role: "player", Position: 2}) ||
			!slices.Equal(cut.LoanLimits[0].BlockedBy, []trace.Key{{Token: 7, Generation: 1}}) {
			t.Fatalf("missing loan at (%d,%d): %+v", p, q, cut.LoanLimits)
		}
	} else if cut.LoanLimits == nil || len(cut.LoanLimits) != 0 {
		t.Fatalf("unexpected limits at (%d,%d): %+v", p, q, cut.LoanLimits)
	}

	possible := map[point]bool{start: true}
	chosen := start
	for n := 0; ; n++ {
		next := make(map[point]bool)
		for x := range possible {
			i, j := x.player, x.court
			player := i < 5 && !(i == 2 && borrowed) && !(i == 3 && j < 3)
			court := j < 5 && !(j == 0 && i < 2) && !(j == 1 && i < 3)
			if player {
				next[point{i + 1, j}] = true
			}
			if court {
				next[point{i, j + 1}] = true
			}
			if player && court {
				next[point{i + 1, j + 1}] = true
			}
		}
		if n == len(cut.Rounds) {
			for x := range next {
				if x.player > chosen.player || x.court > chosen.court {
					t.Fatalf("(%d,%d) stopped at %v before %v", p, q, chosen, x)
				}
			}
			return
		}
		group := cut.Rounds[n]
		switch {
		case slices.Equal(group, []string{"player"}):
			chosen.player++
		case slices.Equal(group, []string{"court"}):
			chosen.court++
		case slices.Equal(group, []string{"player", "court"}):
			chosen.player++
			chosen.court++
		default:
			t.Fatalf("unexpected group %v", group)
		}
		if !next[chosen] {
			t.Fatalf("(%d,%d) cannot reach %v in round %d", p, q, chosen, n)
		}
		for x := range next {
			if x.player > chosen.player || x.court > chosen.court {
				t.Fatalf("(%d,%d) round %d reached %v but %v was possible", p, q, n, chosen, x)
			}
		}
		possible = next
	}
}
