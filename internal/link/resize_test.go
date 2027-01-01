// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
)

func TestResizeBetweenSends(t *testing.T) {
	dir := t.TempDir()
	write := func(name, body string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	write("sender.koto", "resource buffer held; session !Bool.!Bool.end; send true; release held; send false; close; return ();")
	write("reader.koto", "session ?Bool.?Bool.end; recv Bool; recv Bool; close; return ();")
	path := write("room.json", `{"format":"koto/link/1","roles":[{"name":"s","source":"sender.koto","peers":["r","r"]},{"name":"r","source":"reader.koto","peers":["s","s"]}]}`)
	var certificates strings.Builder
	for _, c := range []struct {
		name    string
		cut     string
		minimum int
		fixed   bool
		queued  int
	}{
		{"Between", `{"format":"koto/fifo-cut/1","default_slots":1}`, 1, true, 0},
		{"Full", `{"format":"koto/fifo-cut/1","default_slots":1,"routes":[{"sender":"s","recipient":"r","slots":2}]}`, 2, false, 0},
		{"Last", `{"format":"koto/fifo-cut/1","default_slots":2,"positions":{"s":3,"r":1}}`, 1, false, 1},
		{"Stopped", `{"format":"koto/fifo-cut/1"}`, 0, true, 0},
		{"Zero", `{"format":"koto/fifo-cut/1","default_slots":0,"positions":{"s":0,"r":0}}`, 0, true, 0},
	} {
		report, proof, err := link.PrepareResize(t.Context(), path, write("cut.json", c.cut))
		if err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		if len(report.Routes) != 1 || report.Authorization != nil {
			t.Fatalf("%s: got routes %+v", c.name, report.Routes)
		}
		row := report.Routes[0]
		if row.Minimum != c.minimum || row.Fixed != c.fixed || len(row.Queued) != c.queued || row.Sender != "s" || row.Recipient != "r" {
			t.Fatalf("%s: unexpected bounds or queue %+v", c.name, row)
		}
		if c.queued > 0 && (row.Queued[0].Type != "Bool" || row.Queued[0].Bool) {
			t.Fatalf("%s: expected the second payload, false, got %+v", c.name, row.Queued)
		}
		if certificates.Len() != 0 {
			proof = strings.TrimPrefix(proof, "import Proof\n")
		}
		certificates.WriteString(strings.ReplaceAll(proof, "Koto.ResizeCertificate", "Koto."+c.name))
	}
	// The reader's position determines whether the first vote is still queued.
	// A null count cannot establish that it has consumed zero votes.
	for _, tc := range []struct{ fields, pointer string }{
		{`"default_slots":2,"positions":{"s":3,"r":null}`, "/positions/r"},
		{`"default_slots":null`, "/default_slots"},
		{`"default_slots":2,"proposed":{"default_slots":null}`, "/proposed/default_slots"},
		{`"proposed":null`, "/proposed"},
		{`"routes":[{"sender":"s","recipient":"r","slots":null}]`, "/routes/0/slots"},
	} {
		data := `{"format":"koto/fifo-cut/1",` + tc.fields + `}`
		_, _, err := link.PrepareResize(t.Context(), path, write("cut.json", data))
		if err == nil || !strings.Contains(err.Error(), tc.pointer) {
			t.Errorf("expected error at %s for %s, got %v", tc.pointer, data, err)
		}
	}
	for _, positions := range []map[string]int{{"r": 1}, {"s": 9}, {"unknown": 0}, {"r": -1}} {
		data, err := json.Marshal(map[string]any{"format": "koto/fifo-cut/1", "default_slots": 2, "positions": positions})
		if err != nil {
			t.Fatal(err)
		}
		if _, _, err := link.PrepareResize(t.Context(), path, write("cut.json", string(data))); err == nil {
			t.Fatalf("accepted cut %v", positions)
		}
	}
	for _, c := range []struct {
		name, cut, guard string
	}{
		{"Grow", `{"format":"koto/fifo-cut/1","default_slots":1,"positions":{"s":1},"proposed":{"default_slots":2}}`,
			`[[{"role":0,"position":3},{"role":1,"position":1}]]`},
		{"Drain", `{"format":"koto/fifo-cut/1","default_slots":2,"positions":{"s":3,"r":1},"proposed":{}}`,
			`[[{"role":1,"position":2}]]`},
		{"Always", `{"format":"koto/fifo-cut/1","default_slots":1,"proposed":{"default_slots":1}}`, "[]"},
		{"Never", `{"format":"koto/fifo-cut/1","proposed":{"default_slots":1}}`, "[[]]"},
	} {
		report, proof, err := link.PrepareResize(t.Context(), path, write("cut.json", c.cut))
		if err != nil || report.Authorization == nil {
			t.Fatalf("%s: missing authorization, %v", c.name, err)
		}
		got, err := json.Marshal(report.Authorization.Requirements)
		if err != nil || string(got) != c.guard {
			t.Fatalf("%s: got %s, want %s, %v", c.name, got, c.guard, err)
		}
		proof = strings.TrimPrefix(proof, "import Proof\n")
		certificates.WriteString(strings.ReplaceAll(proof, "Koto.ResizeCertificate", "Koto."+c.name))
	}
	for _, c := range []struct {
		name, cut, row string
	}{
		{"MonitorStuck", `{"format":"koto/fifo-cut/1","monitor":true}`,
			`{"depth_requirements":[],"growth_requirement":[]}`},
		{"MonitorWaiting", `{"format":"koto/fifo-cut/1","default_slots":1,"monitor":true,"proposed":{"default_slots":2}}`,
			`{"depth_requirements":[[{"role":1,"position":2}]],"growth_requirement":[{"role":0,"position":3},{"role":1,"position":1}]}`},
		{"MonitorQuiet", `{"format":"koto/fifo-cut/1","default_slots":1073741824,"monitor":true}`,
			`{"depth_requirements":[[{"role":1,"position":2}],[{"role":1,"position":1}]],"growth_requirement":null}`},
	} {
		report, proof, err := link.PrepareResize(t.Context(), path, write("cut.json", c.cut))
		if err != nil || report.Monitor == nil || len(report.Monitor.Routes) != 1 {
			t.Fatalf("%s: expected a single monitored route, got %+v, %v", c.name, report.Monitor, err)
		}
		raw, err := json.Marshal(report.Monitor.Routes[0])
		if err != nil || string(raw) != c.row {
			t.Fatalf("%s: got %s, want %s, %v", c.name, raw, c.row, err)
		}
		proof = strings.TrimPrefix(proof, "import Proof\n")
		certificates.WriteString(strings.ReplaceAll(proof, "Koto.ResizeCertificate", "Koto."+c.name))
	}
	transfer, err := os.ReadFile(filepath.Join("..", "..", "examples", "lobby", "testdata", "ballots", "transfer.lean"))
	if err != nil {
		t.Fatal(err)
	}
	certificates.WriteString(strings.TrimPrefix(string(transfer), "import Proof\n"))
	replayFIFO(t, certificates.String())
}

func TestReportAuthorization(t *testing.T) {
	dir := t.TempDir()
	write := func(name, body string) string {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	write("sender.koto", "session !Bool.!Bool.end; send true; send false; close; return ();")
	write("desk.koto", "session ?Bool.!Bool.?Bool.end; recv Bool; send true; recv Bool; close; return ();")
	write("referee.koto", "session ?Bool.?Bool.?Bool.?Bool.end; recv Bool; recv Bool; recv Bool; recv Bool; close; return ();")
	var roles, routes, desks []string
	for i := range 4 {
		roles = append(roles,
			fmt.Sprintf(`{"name":"s%[1]d","source":"sender.koto","peers":["d%[1]d","d%[1]d"]}`, i),
			fmt.Sprintf(`{"name":"d%[1]d","source":"desk.koto","peers":["s%[1]d","ref","s%[1]d"]}`, i))
		routes = append(routes, fmt.Sprintf(`{"sender":"s%d","recipient":"d%d","slots":1}`, i, i))
		desks = append(desks, fmt.Sprintf(`"d%d"`, i))
	}
	roles = append(roles, fmt.Sprintf(`{"name":"ref","source":"referee.koto","peers":[%s]}`, strings.Join(desks, ",")))
	room := write("room.json", fmt.Sprintf(`{"format":"koto/link/1","roles":[%s]}`, strings.Join(roles, ",")))
	cut := func(old int, proposed string) string {
		return write("cut.json", fmt.Sprintf(`{"format":"koto/fifo-cut/1","default_slots":%d,"proposed":%s}`, old, proposed))
	}
	proposal := fmt.Sprintf(`{"default_slots":2,"routes":[%s]}`, strings.Join(routes, ","))
	report, certificate, err := link.PrepareResize(t.Context(), room, cut(2, proposal))
	if err != nil {
		t.Fatal(err)
	}
	g := report.Authorization
	if g == nil || !slices.Equal(g.Maximum, []int{3, 4, 3, 4, 3, 4, 3, 4, 5}) ||
		!slices.Equal(g.Slots, []int{1, 2, 1, 2, 1, 2, 1, 2}) || len(g.Requirements) != 4 {
		t.Fatalf("unexpected guard %+v", g)
	}
	for i, alternatives := range g.Requirements {
		want := []link.ProgressThreshold{{Role: 2*i + 1, Position: 1}, {Role: 8, Position: i + 1}}
		if !slices.Equal(alternatives, want) {
			t.Fatalf("desk %d: got %+v, want %+v", i, alternatives, want)
		}
	}
	if _, _, err := link.PrepareResize(t.Context(), room, cut(2, `{"default_slots":-1}`)); err == nil {
		t.Fatal("accepted a negative proposed width")
	}
	replayFIFO(t, certificate)
}

func TestBallotReportAlphabet(t *testing.T) {
	dir := filepath.Join("..", "..", "examples", "lobby", "testdata", "ballots")
	_, certificate, err := link.PrepareResize(t.Context(), filepath.Join(dir, "ring.json"), filepath.Join(dir, "resize.json"))
	if err != nil {
		t.Fatal(err)
	}
	var proof strings.Builder
	proof.WriteString("import Proof\n")
	appendModule := func(source string) {
		for strings.HasPrefix(source, "import ") {
			_, source, _ = strings.Cut(source, "\n")
		}
		// A Lean import keeps the module's open namespaces local to that file.
		proof.WriteString("section\n")
		proof.WriteString(source)
		proof.WriteString("\nend\n")
	}
	appendModule(certificate)
	for _, name := range []string{"Alphabet", "Lanes", "Layouts", "BallotSizes"} {
		data, err := os.ReadFile(filepath.Join(dir, "reports", name+".lean"))
		if err != nil {
			t.Fatal(err)
		}
		appendModule(string(data))
	}
	replayFIFO(t, proof.String())
}
