// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestDiscoveryPortablePair(t *testing.T) {
	const dir = "../../examples/"
	binary := cliBinary(t)
	work := t.TempDir()
	save := func(name string, data []byte) string {
		t.Helper()
		path := filepath.Join(work, name)
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	image, err := os.ReadFile(dir + "branching/echo.kir")
	if err != nil {
		t.Fatal(err)
	}
	save("echo.kir", image)
	visitor, err := os.ReadFile(dir + "gallery/visitor.koto")
	if err != nil {
		t.Fatal(err)
	}
	save("visitor.koto", visitor)
	// The command opens current/../pair.json through the link. The relative
	// sources use the lexical directory of that argument, which is work.
	if err := os.MkdirAll(filepath.Join(work, "season", "round"), 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Join("season", "round"), filepath.Join(work, "current")); err != nil {
		t.Fatal(err)
	}
	save("season/pair.json", []byte(`{"format":"koto/link/1","roles":[
		{"name":"G","source":"echo.kir"},{"name":"P","source":"roles/../visitor.koto"}]}`))
	pair := filepath.Join(work, "current") + "/../pair.json"
	const menu = `{"format":"koto/discovery/1","request":"P","accepts":["A"],
		"kinds":[{"name":"A","leave":"retire","accepts":["B"]},
		{"name":"B","leave":"retire","accepts":["G"]},
		{"name":"C","leave":"spare"}]`
	policy := save("menu.json", []byte(menu+`,"events":[
		{"op":"join","id":"A","kind":"A","generation":2},
		{"op":"join","id":"A2","kind":"A","generation":3},
		{"op":"join","id":"B","kind":"B","generation":1},
		{"op":"join","id":"C","kind":"C","generation":1},
		{"op":"leave","id":"C","generation":1},
		{"op":"join","id":"D","kind":"C","generation":1},
		{"op":"leave","id":"D","generation":1},
		{"op":"retire","id":"D","generation":1}]}`))
	out, err := proofCommand(t, binary, "link", "-emit-lean", "-discover", policy, pair).CombinedOutput()
	if err != nil {
		t.Fatalf("portable pair: %v\n%s", err, out)
	}
	report, cert, err := link.PrepareDiscovery(t.Context(), pair, policy, "", link.ReceiptOptions{})
	if err != nil || cert != string(out) || !strings.Contains(cert, "theorem imageRun0") {
		t.Fatalf("export different from replayed proof: %v", err)
	}
	live := report.Current
	if live == nil || live.Forced || len(live.Roster) != 4 || live.Alternative == nil ||
		live.Alternative.First != "A" || !slices.Equal(live.Alternative.Others, []string{"G", "B", "A"}) ||
		!slices.Equal(live.Alternative.Unused, []string{"C"}) {
		t.Fatalf("unexpected cycle with repeated A: %+v", live)
	}
	for _, suffix := range []string{"}", `,"events":[]}`} {
		input := save("minimal.json", []byte(menu+suffix))
		r, _, err := link.PrepareDiscovery(t.Context(), pair, input, "", link.ReceiptOptions{})
		if err != nil || r.Policy.Forced || (r.Current != nil) != (suffix != "}") || (r.Current != nil && !r.Current.Forced) {
			t.Fatalf("event prefix %s: %+v %v", suffix, r, err)
		}
	}
	save("visitor.koto", append(visitor, '\n'))
	if _, err := verify.CheckDiscovery(t.Context(), cert, pair, policy, ""); err == nil || !strings.Contains(err.Error(), "input bytes differ") {
		t.Fatalf("expected rejection of changed source: %v", err)
	}
}

func TestDiscovery(t *testing.T) {
	const dir = "../../examples/gallery/"
	const pair = dir + "pair.json"
	binary := cliBinary(t)
	for _, tc := range []struct {
		name            string
		stable, current bool
		from, to        string
	}{
		{"preview", false, true, "forced (cut := [name0, name1])", "forced (cut := [name0])"},
		{"withdraw", false, false, "actual : Discovery.Assignment := ⟨name0, [name1]", "actual : Discovery.Assignment := ⟨name0, [name0]"},
		{"open", true, true, "member0, 2, .leave", "member0, 1, .leave"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			input := dir + tc.name + ".json"
			data, err := os.ReadFile(input)
			if err != nil {
				t.Fatal(err)
			}
			out, err := proofCommand(t, binary, "link", "-discover", input, pair).CombinedOutput()
			if err != nil {
				t.Fatalf("discovery: %v\n%s", err, out)
			}
			var result link.DiscoveryReport
			if err := json.Unmarshal(out, &result); err != nil {
				t.Fatal(err)
			}
			if result.Format != "koto/discovery-result/1" || result.Request != "Pip" || result.Host != "Grove" ||
				result.PolicySHA256 != verify.Digest(data) || result.Policy.Forced != tc.stable ||
				result.Current == nil || result.Current.Forced != tc.current || len(result.Current.Roster) != 2 ||
				len(result.Messages) != 2 || result.Proof.InputsSHA256 == "" {
				t.Fatalf("unexpected report %s", out)
			}
			_, cert, err := link.PrepareDiscovery(t.Context(), pair, input, "", link.ReceiptOptions{})
			if err != nil || result.Proof.CertificateSHA256 != verify.Digest([]byte(cert)) {
				t.Fatalf("certificate mismatch: %v", err)
			}
			tampered := strings.Replace(cert, tc.from, tc.to, 1)
			if tampered == cert {
				t.Fatal("missing witness")
			}
			if _, err := verify.Check(t.Context(), tampered); err == nil || !strings.Contains(err.Error(), "decide") {
				t.Fatalf("expected rejection by Lean: %v", err)
			}
		})
	}
	for _, mode := range []string{"-fifo", "-repeat", "-placements", "-local", "-replace=other", "-pool=other", "-resize=other", "-calls=other"} {
		out, err := proofCommand(t, binary, "link", "-discover", dir+"open.json", mode, pair).CombinedOutput()
		if err == nil || !strings.Contains(string(out), "-discover requires") {
			t.Fatalf("mode %s: %v\n%s", mode, err, out)
		}
	}
}

func TestDiscoveryHandoff(t *testing.T) {
	const dir = "../../examples/gallery/"
	const pair, input = dir + "pair.json", dir + "handoff.json"
	data, err := proofCommand(t, cliBinary(t), "link", "-discover", input, pair).CombinedOutput()
	if err != nil {
		t.Fatalf("handoff: %v\n%s", err, data)
	}
	var d link.DiscoveryReport
	if err := json.Unmarshal(data, &d); err != nil {
		t.Fatal(err)
	}
	h := d.Handoff
	if h == nil || len(h.WaitFor) != 1 || len(h.Hold) != 1 || h.Hold[0].ID != "Cy" || h.Hold[0].Generation != 1 ||
		(h.WaitFor[0].ID != "Aya" && h.WaitFor[0].ID != "Bo") || h.WaitFor[0].Op != "leave" || h.WaitFor[0].Generation != 1 ||
		d.Policy.Forced || d.Current == nil || !d.Current.Forced {
		t.Fatalf("expected one departure before Cy: %s", data)
	}
	_, cert, err := link.PrepareDiscovery(t.Context(), pair, input, "", link.ReceiptOptions{})
	if err != nil || d.Proof.CertificateSHA256 != verify.Digest([]byte(cert)) {
		t.Fatalf("plan proof: %v", err)
	}
	for _, edit := range [][2]string{
		{"def held : List Discovery.Event := [⟨member2, 1, .join kind2⟩]", "def held : List Discovery.Event := []"},
		{"[member0, member1], ⟨name0,", "[member0], ⟨name0,"},
	} {
		broken := strings.Replace(cert, edit[0], edit[1], 1)
		if broken == cert {
			t.Fatal("missing plan witness")
		}
		if _, err := verify.Check(t.Context(), broken); err == nil || !strings.Contains(err.Error(), "decide") {
			t.Fatalf("expected plan rejection by Lean: %v", err)
		}
	}
}

func TestHandoffSpare(t *testing.T) {
	const pair = "../../examples/gallery/pair.json"
	const policy = `{"format":"koto/discovery/1","request":"Pip","accepts":["A"],
		"kinds":[{"name":"A","accepts":["B"],"leave":"retire"},{"name":"B","leave":"spare"}],
		"events":[{"op":"join","id":"q","kind":"A","generation":1},
		  {"op":"join","id":"p","kind":"A","generation":1},
		  {"op":"join","id":"B","kind":"B","generation":3}],
		"handoff":[{"op":"leave","id":"B","generation":3},
		  {"op":"leave","id":"q","generation":1},{"op":"leave","id":"p","generation":1}]}`
	input := filepath.Join(t.TempDir(), "spare.json")
	if err := os.WriteFile(input, []byte(policy), 0600); err != nil {
		t.Fatal(err)
	}
	d, proof, err := link.PrepareDiscovery(t.Context(), pair, input, "", link.ReceiptOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if d.Handoff == nil || len(d.Handoff.WaitFor) != 2 || len(d.Handoff.Hold) != 1 || d.Handoff.Hold[0].ID != "B" {
		t.Fatalf("expected both identical kinds to withdraw before the spare: %+v", d.Handoff)
	}
	out, err := proofCommand(t, cliBinary(t), "link", "-emit-lean", "-discover", input, pair).CombinedOutput()
	if err != nil || string(out) != proof {
		t.Fatalf("spare handoff proof: %v\n%s", err, out)
	}
	for _, edit := range [][2]string{
		{`"id":"p","generation":1`, `"id":"q","generation":1`},
		{`"id":"p","generation":1`, `"id":"p","generation":2`},
		{`,{"op":"leave","id":"p","generation":1}`, ""},
	} {
		bad := strings.Replace(policy, edit[0], edit[1], 1)
		if err := os.WriteFile(input, []byte(bad), 0600); err != nil {
			t.Fatal(err)
		}
		if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, "", link.ReceiptOptions{}); err == nil {
			t.Fatalf("accepted invalid batch: %s", bad)
		}
	}
}

func TestDiscoveryApplied(t *testing.T) {
	const dir = "../../examples/gallery/"
	const pair, input = dir + "pair.json", dir + "handoff.json"
	d, plan, err := link.PrepareDiscovery(t.Context(), pair, input, "", link.ReceiptOptions{})
	if err != nil {
		t.Fatal(err)
	}
	log := filepath.Join(t.TempDir(), "applied.json")
	digest := verify.Digest([]byte(plan))
	save := func(events string) []byte {
		t.Helper()
		raw := []byte(`{"format":"koto/applied/1","Plan_SHA256":"` + digest + `","events":` + events + `}`)
		if err := os.WriteFile(log, raw, 0600); err != nil {
			t.Fatal(err)
		}
		return raw
	}
	// Waiting for the other player would also be optimal. The host
	// must follow the plan it installed, even on a safe alternative.
	first, other := "Aya", "Bo"
	if d.Handoff.WaitFor[0].ID == other {
		first, other = other, first
	}
	leave := func(id string) string { return `{"op":"leave","id":"` + id + `","generation":1}` }
	wait, free := leave(first), leave(other)
	const join = `{"op":"join","id":"Cy","generation":1,"kind":"Glass"}`
	for _, tc := range []struct{ events, problem string }{
		{"null", "events array"},
		{"[" + join + "," + wait + "," + free + "]", "event 1"},
		{"[" + free + "," + join + "," + wait + "]", "event 2"},
		{"[" + wait + "," + wait + "]", "event 2"},
		{"[" + strings.Replace(wait, ":1", ":2", 1) + "]", "pending change"},
		{"[" + strings.Replace(wait, "leave", "retire", 1) + "]", "pending change"},
		{"[" + wait + "," + strings.Replace(join, "Glass", "Music", 1) + "]", "pending change"},
	} {
		save(tc.events)
		if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{}); err == nil || !strings.Contains(err.Error(), tc.problem) {
			t.Fatalf("log %s: expected %q, got %v", tc.events, tc.problem, err)
		}
	}
	save("[]")
	empty, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{})
	if err != nil || empty.Applied == nil || empty.Applied.Remaining != 3 || !slices.Equal(empty.Current.Roster, empty.Applied.Roster) {
		t.Fatalf("empty log changed the roster: %+v, %v", empty.Applied, err)
	}
	if peak := empty.Applied.PublicationsFirst; peak.Forced || peak.Alternative == nil ||
		peak.Alternative.First != "Lantern" || len(peak.Roster) != 3 {
		t.Fatalf("missing counterexample before either departure: %+v", peak)
	}
	if _, _, err := link.PrepareDiscovery(t.Context(), pair, dir+"open.json", log, link.ReceiptOptions{}); err == nil || !strings.Contains(err.Error(), "requires a handoff") {
		t.Fatalf("log without handoff: %v", err)
	}
	// Either departure leaves two changes pending. Only the selected
	// withdrawal enables Cy. A completed batch must report an empty array.
	binary := cliBinary(t)
	counter, err := proofCommand(t, binary, "link", "-emit-lean", "-discover", input, "-applied", log, pair).CombinedOutput()
	if err != nil || !strings.Contains(string(counter), "theorem orderMatters") {
		t.Fatalf("unchecked counterexample: %v\n%s", err, counter)
	}
	// The visible roster still forces Grove. Substituting it for the
	// publications-first replay must fail even with a valid roster.
	swapped := strings.Replace(string(counter), "some peakBook := by decide", "some afterBook := by decide", 1)
	if _, err := verify.Check(t.Context(), swapped); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("Lean accepted the wrong replay book: %v", err)
	}
	for _, tc := range []struct{ visible, enabled string }{
		{free, wait},
		{wait, join + "," + free},
		{wait + "," + free + "," + join, ""},
	} {
		save("[" + tc.visible + "]")
		out, err := proofCommand(t, binary, "link", "-discover", input, "-applied", log, pair).CombinedOutput()
		if err != nil {
			t.Fatalf("replay after %s: %v\n%s", tc.visible, err, out)
		}
		var report link.DiscoveryReport
		var want link.Applied
		if err := json.Unmarshal([]byte("["+tc.enabled+"]"), &want.Enabled); err != nil {
			t.Fatal(err)
		}
		if err := json.Unmarshal(out, &report); err != nil || report.Applied == nil ||
			report.Applied.Enabled == nil || !slices.Equal(report.Applied.Enabled, want.Enabled) {
			t.Fatalf("after %s: want enabled [%s], got %s: %v", tc.visible, tc.enabled, out, err)
		}
		if !report.Applied.PublicationsFirst.Forced {
			t.Fatalf("after %s every remaining order should preserve Grove", tc.visible)
		}
	}
	raw := save("[" + wait + "," + join + "]")
	r, cert, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{})
	if err != nil {
		t.Fatal(err)
	}
	a := r.Applied
	if a == nil || a.PlanSHA256 != digest || a.LogSHA256 != verify.Digest(raw) || a.Remaining != 1 ||
		!slices.Equal(r.Current.Roster, d.Current.Roster) || len(a.Roster) != 2 || a.Roster[0].ID != "Cy" || a.Roster[1].ID != other {
		t.Fatalf("unexpected partial replay: %+v", a)
	}
	for _, args := range [][]string{
		{"link", "-applied", log, pair},
		{"link", "-discover", input, "-applied=", pair},
	} {
		if out, err := proofCommand(t, binary, args...).CombinedOutput(); err == nil || !strings.Contains(string(out), "-applied requires") {
			t.Fatalf("invalid replay %v: %v\n%s", args, err, out)
		}
	}
	out, err := proofCommand(t, binary, "link", "-discover", input, "-applied", log, "-emit-lean", pair).CombinedOutput()
	if err != nil || string(out) != cert {
		t.Fatalf("applied proof: %v\n%s", err, out)
	}
	// Both changes have taken effect at the last cut in either order.
	broken := strings.Replace(cert, "plan.InOrder applied :=", "plan.InOrder applied.reverse :=", 1)
	if _, err := verify.Check(t.Context(), broken); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("Lean accepted the premature publication: %v", err)
	}
	const enabled = "def enabled : List Discovery.Event := "
	broken = strings.Replace(cert, enabled, enabled+"applied ++ ", 1)
	if _, err := verify.Check(t.Context(), broken); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("Lean allowed already applied changes to run again: %v", err)
	}
	// Change the file and the embedded bytes together. Both histories
	// are legal and equally long, but they leave different rosters.
	literal := func(data []byte) string {
		var b strings.Builder
		lang.WriteSourceBytes(&b, string(data))
		return b.String()
	}
	departures := save("[" + wait + "," + free + "]")
	mismatched := strings.Replace(cert, literal(raw), literal(departures), 1)
	if _, err := verify.CheckDiscovery(t.Context(), mismatched, pair, input, log); err == nil || !strings.Contains(err.Error(), "handoff input differs") {
		t.Fatalf("expected rejection of an unrelated valid history: %v", err)
	}
	// A kind's departure rule belongs to the policy even when this
	// particular log never exercises it.
	source, err := os.ReadFile(input)
	if err != nil {
		t.Fatal(err)
	}
	const glass = `"accepts": ["Grove"], "leave": "retire"`
	changed := []byte(strings.Replace(string(source), glass, strings.Replace(glass, "retire", "spare", 1), 1))
	otherPolicy := filepath.Join(t.TempDir(), "policy.json")
	if err := os.WriteFile(otherPolicy, changed, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(log, raw, 0600); err != nil {
		t.Fatal(err)
	}
	mismatched = strings.Replace(cert, literal(source), literal(changed), 1)
	if _, err := verify.CheckDiscovery(t.Context(), mismatched, pair, otherPolicy, log); err == nil || !strings.Contains(err.Error(), "handoff input differs") {
		t.Fatalf("expected rejection of a different policy: %v", err)
	}
	if err := os.WriteFile(log, append(raw, '\n'), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := verify.CheckDiscovery(t.Context(), cert, pair, input, log); err == nil || !strings.Contains(err.Error(), "input bytes differ") {
		t.Fatalf("expected rejection of changed log bytes: %v", err)
	}
	// The digest of a previous replay cannot stand in for the installed plan.
	digest = verify.Digest([]byte(cert))
	save("[]")
	if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{}); err == nil || !strings.Contains(err.Error(), "plan_sha256") {
		t.Fatalf("expected rejection of a different plan: %v", err)
	}
}
