// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

const series = "../../examples/penalty-kick/series/"

func TestRecurringPeerSchemas(t *testing.T) {
	dir := t.TempDir()
	room := filepath.Join(dir, "room.json")
	writeLog(t, room, `{"format":"koto/link/1","roles":[
		{"name":"a","source":"a.koto"},{"name":"b","source":"b.koto"},
		{"name":"c","source":"c.koto"},{"name":"d","source":"d.koto"}]}`)
	// All four roles transfer a one-bit Report. Only the nested enum
	// determines whether In is encoded by false or true.
	const (
		send = "session !Report.repeat; start S(); state S() { send Report(In); become S(); }"
		recv = "session ?Report.repeat; start S(); state S() { recv Report as x; become S(); }"
	)
	role := func(name, cases, body string) {
		t.Helper()
		writeLog(t, filepath.Join(dir, name+".koto"),
			"role Player { type Event = "+cases+"; type Report = (event: Event); "+body+" }")
	}
	role("a", "In | Out", send)
	role("b", "Out | In", send)
	role("c", "Out | In", recv)
	role("d", "In | Out", recv)
	report, _, err := link.PrepareRecurring(room)
	if err != nil {
		t.Fatal(err)
	}
	if len(report.Period) != 1 || len(report.Period[0]) != 2 ||
		report.Period[0][0].Recipient != "d" || report.Period[0][1].Recipient != "c" {
		t.Fatalf("wrong inferred routes: %v", report.Period)
	}
	t.Run("before the first bit", func(t *testing.T) {
		requireLinkLean(t)
		calls := filepath.Join(dir, "calls.json")
		writeLog(t, calls, `{"format":"koto/role-calls/1","traces":{"a":"empty","b":"empty","c":"empty","d":"empty"}}`)
		writeLog(t, filepath.Join(dir, "empty"), `{"requests":[],"events":[]}`)
		_, proof, err := link.PrepareRecordings(room, calls, true)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := verify.CheckPortLink(t.Context(), proof, room, calls); err != nil {
			t.Fatal(err)
		}
	})
	role("b", "In | Out", send)
	role("c", "In | Out", recv)
	if _, _, err := link.PrepareRecurring(room); err == nil || !strings.Contains(err.Error(), "ambiguous peer") {
		t.Fatalf("expected ambiguity with identical schemas, got %v", err)
	}
}

func TestRecordedParticipantNames(t *testing.T) {
	requireLinkLean(t)
	dir := t.TempDir()
	room, calls := filepath.Join(dir, "room.json"), filepath.Join(dir, "calls.json")
	// U+E0067 occurs in emoji flag sequences. Neither its Go spelling
	// nor the Go escape for backspace is a valid Lean character literal.
	writeLog(t, room, `{"format":"koto/link/1","Roles":[
		{"Name":"Team\udb40\udc67","source":"send.koto"},
		{"name":"Team\b","source":"recv.koto"}]}`)
	// Traces is a record field. Team names inside the map are exact keys.
	writeLog(t, calls, `{"format":"koto/role-calls/1","Traces":{
		"Team\u0008":"recv.json","Team\udb40\udc67":"send.json"}}`)
	writeLog(t, filepath.Join(dir, "send.koto"), `role A { session !Bool.repeat; start S(); state S() { send true; become S(); } }`)
	writeLog(t, filepath.Join(dir, "recv.koto"), `role B { session ?Bool.repeat; start S(); state S() { recv Bool as x; become S(); } }`)
	writeLog(t, filepath.Join(dir, "send.json"), `{"requests":[],"Events":[{"kind":"poll","Control":"ok","progress":1}]}`)
	writeLog(t, filepath.Join(dir, "recv.json"), `{"requests":[],"events":[{"kind":"poll","control":"ok","progress":1,"value":true}]}`)
	report, proof, err := link.PrepareRecordings(room, calls, false)
	if err != nil {
		t.Fatal(err)
	}
	if len(report.Messages) != 1 || report.Messages[0].Sender != "Team\U000e0067" || report.Messages[0].Recipient != "Team\b" {
		t.Fatalf("wrong participants: %v", report.Messages)
	}
	if _, err := verify.CheckPortLink(t.Context(), proof, room, calls); err != nil {
		t.Fatal(err)
	}
}

func TestRecordedSeries(t *testing.T) {
	room, index := series+"series.json", series+"cut.json"
	buf, proof, err := link.PrepareRecordings(room, index, true)
	if err != nil {
		t.Fatal(err)
	}
	if buf.Conflict != "" || buf.Minimum == nil || *buf.Minimum != 1 || len(buf.Turns) != 9 ||
		len(buf.Pending) != 1 || buf.Pending[0].Sender != "keeper" || buf.Pending[0].Recipient != "referee" ||
		!slices.Equal(buf.Pending[0].Bits, []bool{true}) {
		t.Fatalf("next dive missing: %q, %v", buf.Conflict, buf.Pending)
	}
	if strings.Count(proof, "theorem kernel_execution ") != len(buf.Participants) {
		t.Fatal("each recorded participant needs a kernel execution")
	}
	gk := buf.Participants[2]
	if gk.Commits != 3 || !slices.Equal(gk.Execution.Offers, []int{4, 7, 7, 5, 7}) {
		t.Fatalf("pending polls changed the keeper's history: %v %d", gk.Execution.Offers, gk.Commits)
	}
	sync, _, err := link.PrepareRecordings(room, index, false)
	if err != nil || !strings.Contains(sync.Conflict, `role "keeper" action 3 (send to "referee")`) {
		t.Fatalf("rendezvous with an unmatched send: %q %v", sync.Conflict, err)
	}
}

func TestRecordedInputs(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "cut.json")
	for _, records := range []string{
		`"keeper":"a","striker":"b"`,
		`"keeper":"a","referee":"b","umpire":"c"`,
		`"keeper":"a","striker":"b","striker":"c","referee":"d"`,
	} {
		writeLog(t, path, `{"format":"koto/role-calls/1","traces":{`+records+`}}`)
		if _, _, err := link.PrepareRecordings(series+"series.json", path, true); err == nil || os.IsNotExist(err) {
			t.Fatalf("expected to reject roster before opening traces: %s, %v", records, err)
		}
	}
}

// The relay sends two bits to its successor, then receives two from its
// predecessor. Explore all prefixes directly as triples of commit counts.
func reachableRelayPrefixes(width int) map[[3]int]bool {
	seen := make(map[[3]int]bool)
	var visit func([3]int)
	visit = func(at [3]int) {
		if seen[at] {
			return
		}
		seen[at] = true
		for i, n := range at {
			if n == 4 {
				continue
			}
			if n < 2 {
				if n-max(0, at[(i+1)%3]-2) >= width {
					continue
				}
			} else if min(2, at[(i+2)%3]) <= n-2 {
				continue
			}
			next := at
			next[i]++
			visit(next)
		}
	}
	visit([3]int{})
	return seen
}

func TestRecordedRelayPrefixes(t *testing.T) {
	dir := t.TempDir()
	calls := filepath.Join(dir, "calls.json")
	const room = "../../examples/relay/relay.json"
	const send = `{"kind":"poll","control":"ok","progress":0}`
	const recv = `{"kind":"poll","control":"ok","progress":1,"value":%t}`
	for i := range 3 {
		// Only Ada (participant zero) has the baton.
		word := []string{send, send, fmt.Sprintf(recv, i == 1), fmt.Sprintf(recv, false)}
		for n := range 5 {
			writeLog(t, filepath.Join(dir, fmt.Sprint(i, ".", n)), `{"requests":[],"events":[`+strings.Join(word[:n], ",")+`]}`)
		}
	}
	least := make(map[[3]int]int)
	for width := 2; width >= 0; width-- {
		for at := range reachableRelayPrefixes(width) {
			least[at] = width
		}
	}
	for k := range 125 {
		at := [3]int{k % 5, k / 5 % 5, k / 25}
		writeLog(t, calls, fmt.Sprintf(`{"format":"koto/role-calls/1","traces":{"Ada":"0.%d","Bo":"1.%d","Cy":"2.%d"}}`, at[0], at[1], at[2]))
		r, proof, err := link.PrepareRecordings(room, calls, true)
		if err != nil {
			t.Fatalf("%v: %v", at, err)
		}
		want, ok := least[at]
		if (r.Conflict == "") != ok || ok && (r.Minimum == nil || *r.Minimum != want) {
			t.Fatalf("%v: want reachable=%t width=%d, got %v %q", at, ok, want, r.Minimum, r.Conflict)
		}
		if at == [3]int{2, 3, 1} {
			// Bo received only the first field from Ada. The second is false.
			if !slices.ContainsFunc(r.Pending, func(q link.PendingBits) bool {
				return q.Sender == "Ada" && q.Recipient == "Bo" && slices.Equal(q.Bits, []bool{false})
			}) {
				t.Fatalf("wrong partial message: %v", r.Pending)
			}
		}
		switch at {
		case [3]int{}, [3]int{0, 3, 0}, [3]int{2, 3, 1}:
			t.Run(fmt.Sprint(at), func(t *testing.T) {
				requireLinkLean(t)
				if _, err := verify.CheckPortLink(t.Context(), proof, room, calls); err != nil {
					t.Fatal(err)
				}
			})
		}
	}
}

func TestRecordedVerdict(t *testing.T) {
	requireLinkLean(t)
	room := series + "series.json"
	dir := t.TempDir()
	for _, file := range []string{"cut.json", "referee.json", "striker.json"} {
		data, err := os.ReadFile(series + file)
		if err != nil {
			t.Fatal(err)
		}
		writeLog(t, filepath.Join(dir, file), string(data))
	}
	calls, keeper := filepath.Join(dir, "cut.json"), filepath.Join(dir, "keeper.json")
	check := func(fifo, compatible bool) string {
		t.Helper()
		report, proof, err := link.PrepareRecordings(room, calls, fifo)
		if err != nil || (report.Conflict == "") != compatible {
			t.Fatalf("expected compatible=%t: %q, %v", compatible, report.Conflict, err)
		}
		if _, err := verify.CheckPortLink(t.Context(), proof, room, calls); err != nil {
			t.Fatal(err)
		}
		return proof
	}
	data, err := os.ReadFile(series + "keeper.json")
	if err != nil {
		t.Fatal(err)
	}
	writeLog(t, keeper, string(data))
	check(false, false)
	good := check(true, true)
	// One changed bit leaves the local trace well typed and the counts
	// identical, but no queue capacity can explain this reply.
	writeLog(t, keeper, strings.Replace(string(data), `"value": true`, `"value": false`, 1))
	if _, err := verify.CheckPortLink(t.Context(), good, room, calls); err == nil {
		t.Fatal("accepted the old certificate for a different recording")
	}
	check(true, false)
	writeLog(t, keeper, `{"requests":[],"events":[{"kind":"poll","control":"ok","progress":0},{"kind":"poll","control":"ok","progress":1,"value":true}]}`)
	check(false, true)
}
