// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestRecurringSeries(t *testing.T) {
	report, cert, err := PrepareRecurring("../../examples/penalty-kick/series/series.json")
	if err != nil {
		t.Fatal(err)
	}
	if len(report.Prefix) != 0 || len(report.Period) != 4 || !strings.Contains(cert, "theorem repeated") {
		t.Fatalf("expected four recurring rounds, got %+v", report)
	}
	for i, m := range report.Period {
		if len(m) != 4 || m[0].Sender != "striker" || m[1].Sender != "keeper" ||
			m[2].Recipient != "striker" || m[3].Recipient != "keeper" ||
			m[2].Value.Bool != (i%2 == 0) || m[2].Value != m[3].Value {
			t.Fatalf("round %d: %v", i, m)
		}
	}
}

func TestRecurringRecordPrefix(t *testing.T) {
	// The first report announces arrival. Only later reports repeat.
	// Peer inference sees one message, the schedule must carry both bits.
	dir := t.TempDir()
	const record = "type Status = (present: Bool, ready: Bool); "
	for name, source := range map[string]string{
		"link.json": `{"format":"koto/link/1","roles":[{"name":"player","source":"a.koto"},{"name":"room","source":"b.koto"}]}`,
		"a.koto": "role Player { " + record + `session !Status.repeat;
			start Report(false);
			state Report(ready: Bool) { send Status(true, ready); become Report(true); }
		}`,
		"b.koto": "role Room { " + record + `session ?Status.repeat;
			start Listen();
			state Listen() { recv Status as report; become Listen(); }
		}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	report, _, err := PrepareRecurring(filepath.Join(dir, "link.json"))
	if err != nil {
		t.Fatal(err)
	}
	if len(report.Prefix) != 1 || len(report.Period) != 1 || len(report.Positions) != 2 ||
		report.Positions[0] == 0 || report.Positions[1] != 0 {
		t.Fatalf("expected one arrival before the shared cycle: %+v", report)
	}
	for i, round := range [][]Message{report.Prefix[0], report.Period[0]} {
		if len(round) != 2 || !round[0].Value.Bool || round[1].Value.Bool != (i == 1) {
			t.Fatalf("round %d lost the status field order: %v", i, round)
		}
	}
}

func TestRecurringLinkRefusal(t *testing.T) {
	dir := t.TempDir()
	write := func(file, body string) string {
		t.Helper()
		path := filepath.Join(dir, file)
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	path := write("link.json", `{"format":"koto/link/1","roles":[{"name":"a","source":"a.koto","peers":["b"]},{"name":"b","source":"b.koto","peers":["a"]}]}`)
	write("a.koto", "role A {type Event = In | Out; session !Event.repeat; start S(); state S() {send In; become S();}}")
	for _, tc := range []struct{ source, want string }{
		{"session end;close;return ();", "requires recurring"},
		{"role B {type Event = Out | In; session ?Event.repeat; start S(); state S(){recv Event as v; become S();}}", "messages disagree"},
		{"role B {type Event = In | Out; session ?Event.repeat; start S(); state S(){recv Event as v; close; return ();}}", "exits"},
		{"role B {type Event = In | Out; session !Event.repeat; start S(); state S(){send Out; become S();}}", "cannot rendezvous"},
	} {
		write("b.koto", tc.source)
		if _, _, err := PrepareRecurring(path); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("expected %s, got %v", tc.want, err)
		}
	}
}
