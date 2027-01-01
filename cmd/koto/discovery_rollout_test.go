// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestDiscoveryRollout(t *testing.T) {
	const dir = "../../examples/gallery/"
	const pair, input = dir + "pair.json", dir + "handoff.json"
	d, plan, err := link.PrepareDiscovery(t.Context(), pair, input, "", link.ReceiptOptions{})
	if err != nil {
		t.Fatal(err)
	}
	digest := verify.Digest([]byte(plan))
	log := filepath.Join(t.TempDir(), "rollout.json")
	save := func(plans, before, after string) []byte {
		t.Helper()
		raw := []byte(`{"format":"koto/rollout/1","plan_sha256":"` + digest + `","events":[` + before +
			`],"plans":[` + plans + `],"commits":[` + after + `]}`)
		if err := os.WriteFile(log, raw, 0600); err != nil {
			t.Fatal(err)
		}
		return raw
	}
	const aya = `{"op":"leave","id":"Aya","generation":1}`
	const bo = `{"op":"leave","id":"Bo","generation":1}`
	const cy = `{"op":"join","id":"Cy","generation":1,"kind":"Glass"}`
	gate := func(need string) string { return `{"wait_for":[` + need + `],"hold":[` + cy + `]}` }
	other := bo
	if d.Handoff.WaitFor[0].ID == "Bo" {
		other = aya
	}
	mixed := other + "," + cy
	either := gate(aya) + "," + gate(bo)
	for _, tc := range []struct{ plans, before, after, problem string }{
		{"", "", "", "nonempty"},
		{gate(aya + "," + aya), "", "", "distinct withdrawal"},
		{gate(cy), "", "", "distinct withdrawal"},
		{strings.Replace(gate(aya), cy, bo, 1), "", "", "distinct publication"},
		{strings.Replace(gate(aya), ":1", ":2", 1), "", "", "generation 2"},
		{either, mixed, "", "event 2"},
		{either, "", cy, "complete plan"},
		{either, other, other, "pending change"},
		{either, "", strings.Replace(mixed, ":1", ":2", 1), "pending change"},
		{gate(""), "", other, "incompatible"},
	} {
		save(tc.plans, tc.before, tc.after)
		if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{}); err == nil || !strings.Contains(err.Error(), tc.problem) {
			t.Fatalf("%+v: %v", tc, err)
		}
	}
	binary := cliBinary(t)
	check := func(options ...string) *link.Rollout {
		t.Helper()
		args := append([]string{"link", "-discover", input, "-applied", log}, options...)
		out, err := proofCommand(t, binary, append(args, pair)...).CombinedOutput()
		if err != nil {
			t.Fatalf("rollout: %v\n%s", err, out)
		}
		var report link.DiscoveryReport
		if err := json.Unmarshal(out, &report); err != nil || report.Applied == nil ||
			report.Applied.PlanSHA256 != digest || report.Applied.Rollout == nil {
			t.Fatalf("rollout report: %v\n%s", err, out)
		}
		return report.Applied.Rollout
	}
	// The opening test alone succeeds. A release requiring nothing
	// nevertheless permits Cy to take the competing route immediately.
	save(gate(""), "", "")
	if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{Limit: 3}); err == nil ||
		!strings.Contains(err.Error(), "compatible rollout") {
		t.Fatalf("expected no table on a conflict: %v", err)
	}
	if r := check(); r.Compatible || r.Conflict == nil || len(r.Conflict.Events) != 1 ||
		r.Conflict.Events[0].ID != "Cy" || r.Conflict.Alternative.First != "Lantern" || r.Guard != nil ||
		r.Enabled != nil || r.Routes != nil {
		t.Fatalf("missing conflict: %+v", r)
	}
	// The combined answer needs only Aya. A switch to the stricter
	// plan after Aya leaves must still distinguish Bo's withdrawal.
	strict := gate(aya) + "," + gate(bo+","+aya)
	save(strict, "", "")
	r := check()
	if !r.Compatible || r.Receipts != nil || len(r.Guard.WaitForAny) != 1 || len(r.Guard.WaitForAny[0]) != 1 ||
		r.Guard.WaitForAny[0][0].ID != "Aya" || len(r.Routes) != 2 {
		t.Fatalf("wrong individual and combined dependencies: %+v", r)
	}
	for i, id := range []string{"Aya", "Bo"} {
		row := r.Routes[i]
		if row.Withdrawal.ID != id || len(row.Publications) != 1 || row.Publications[0] != d.Handoff.Hold[0] {
			t.Fatalf("route %d: %+v", i, row)
		}
	}
	_, proof, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{})
	if err != nil {
		t.Fatal(err)
	}
	const rows = "def noticeRoutes : List Notice.Route := "
	// Keep the pooled answer and remove just Bo's route.
	truncated := strings.Replace(proof, rows, rows+"List.take 1 ", 1)
	if _, err := verify.Check(t.Context(), truncated); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected rejection of a missing route: %v", err)
	}
	for _, args := range [][]string{
		{"link", "-followup", "-discover", input, "-applied", log, pair},
		{"link", "-followup", "-receipts", "3", "-discover", input, "-applied", log, pair},
		{"link", "-receipts", "3", pair},
		{"link", "-receipts", "0", "-discover", input, "-applied", log, pair},
		{"link", "-receipts", "-1", "-discover", input, "-applied", log, pair},
		{"link", "-receipts", "2", "-discover", input, "-applied", log, pair},
	} {
		if out, err := proofCommand(t, binary, args...).CombinedOutput(); err == nil || !strings.Contains(string(out), "-receipts") {
			t.Fatalf("expected rejection of %v: %v\n%s", args, err, out)
		}
	}
	table := check("-receipts", "3").Receipts
	if table == nil || table.Alphabet != 3 || len(table.Groups) != 1 || table.Groups[0].Stride != 1 ||
		len(table.Groups[0].Withdrawals) != 2 || table.Groups[0].Withdrawals[1] != r.Routes[1].Withdrawal ||
		len(table.Groups[0].Publications) != 1 || table.Groups[0].Publications[0] != r.Routes[0].Publications[0] {
		t.Fatalf("expected one count for both withdrawals: %+v", table)
	}
	_, code, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{Limit: 3})
	if err != nil {
		t.Fatal(err)
	}
	for _, change := range []struct{ from, to string }{
		{"replyGroups : List Replies.Group := ", "replyGroups : List Replies.Group := List.drop 1 "},
		{"replyLabels : List Nat := ", "replyLabels : List Nat := List.map (fun _ => 0) "},
		{"replyProbes : List Nat := ", "replyProbes : List Nat := List.take 2 "},
	} {
		modified := strings.Replace(code, change.from, change.to, 1)
		if _, err := verify.Check(t.Context(), modified); err == nil || !strings.Contains(err.Error(), "decide") {
			t.Fatalf("expected rejection of %s: %v", change.to, err)
		}
	}
	paired := check("-followup", "-receipts", "4").Receipts
	if paired == nil || paired.Alphabet != 3 || len(paired.Labels) != 4 ||
		len(paired.Followup) != 3 || paired.Followup[1] != [2]int{1, 2} {
		t.Fatalf("expected separate Aya and Bo keys with one common label: %+v", paired)
	}
	_, retained, err := link.PrepareDiscovery(t.Context(), pair, input, log,
		link.ReceiptOptions{Limit: 4, Followup: true})
	if err != nil {
		t.Fatal(err)
	}
	// The original permissions still agree. Only the second answer is wrong.
	const slots = "def replySlots : Pairing.Slots := [(0, 0), "
	swapped := strings.Replace(retained, slots+"(1, 2)", slots+"(1, 1)", 1)
	if _, err := verify.Check(t.Context(), swapped); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected rejection of an incorrect second key: %v", err)
	}
	save(strict, "", aya)
	if r := check(); !r.Compatible || len(r.Guard.WaitForAny[0]) != 0 ||
		len(r.Routes) != 1 || r.Routes[0].Withdrawal.ID != "Bo" {
		t.Fatalf("wrong routes after Aya leaves: %+v", r)
	}
	// A superset precedes its subsets. A repeated clause follows them.
	raw := save(gate(aya+","+bo)+","+either+","+gate(bo), "", "")
	if r := check(); !r.Compatible || len(r.Enabled) != 2 || len(r.Guard.Hold) != 1 ||
		r.Guard.Hold[0].ID != "Cy" || len(r.Guard.WaitForAny) != 2 ||
		r.Guard.WaitForAny[0][0].ID != "Aya" || r.Guard.WaitForAny[1][0].ID != "Bo" {
		t.Fatalf("wrong guard: %+v", r)
	}
	_, cert, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{})
	if err != nil {
		t.Fatal(err)
	}
	const decl = "def waitForAny : List (List Discovery.Event) := "
	broken := strings.Replace(cert, decl, decl+"[[]] ++ ", 1)
	if _, err := verify.Check(t.Context(), broken); err == nil || !strings.Contains(err.Error(), "decide") {
		t.Fatalf("expected rejection of an extra immediate release: %v", err)
	}
	// Replace the file and its embedded bytes together. Even equivalent
	// authorizations must agree with the actual plans in the input.
	literal := func(data []byte) string {
		var b strings.Builder
		lang.WriteSourceBytes(&b, string(data))
		return b.String()
	}
	replacement := save(either, "", "")
	mismatch := strings.Replace(cert, literal(raw), literal(replacement), 1)
	if _, err := verify.CheckDiscovery(t.Context(), mismatch, pair, input, log); err == nil || !strings.Contains(err.Error(), "rollout input differs") {
		t.Fatalf("expected rejection of changed plans: %v", err)
	}
	snapshot := func(after, sources string) []byte {
		t.Helper()
		raw := save(strict, "", after)
		raw = append(raw[:len(raw)-1], `,"snapshot_sources":[`+sources+`]}`...)
		if err := os.WriteFile(log, raw, 0600); err != nil {
			t.Fatal(err)
		}
		return raw
	}
	for _, bad := range []struct{ after, sources string }{
		{"", aya + "," + aya}, {"", cy}, {"", strings.Replace(aya, ":1", ":2", 1)}, {aya, aya},
	} {
		snapshot(bad.after, bad.sources)
		if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{Limit: 4}); err == nil ||
			!strings.Contains(err.Error(), "snapshot_sources") {
			t.Fatalf("invalid snapshot %+v: %v", bad, err)
		}
	}
	raw = snapshot("", aya)
	if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{}); err == nil || !strings.Contains(err.Error(), "-receipts") {
		t.Fatalf("snapshot declaration silently ignored: %v", err)
	}
	if _, _, err := link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{Limit: 3}); err == nil ||
		!strings.Contains(err.Error(), "limit") {
		t.Fatalf("expected four keys after separating Aya: %v", err)
	}
	table = check("-receipts", "4").Receipts
	if table == nil || table.Alphabet != 4 || len(table.Groups) != 2 || len(table.SnapshotSources) != 1 ||
		table.SnapshotSources[0] != r.Routes[0].Withdrawal {
		t.Fatalf("expected an individual snapshot digit for Aya: %+v", table)
	}
	_, cert, err = link.PrepareDiscovery(t.Context(), pair, input, log, link.ReceiptOptions{Limit: 4})
	if err != nil {
		t.Fatal(err)
	}
	// Bo and Aya have identical audiences and yield the same table
	// size. Changing who can be covered changes the decoder.
	replacement = snapshot("", bo)
	mismatch = strings.Replace(cert, literal(raw), literal(replacement), 1)
	if _, err := verify.CheckDiscovery(t.Context(), mismatch, pair, input, log); err == nil ||
		!strings.Contains(err.Error(), "snapshot sources differ") {
		t.Fatalf("expected rejection of changed snapshot sources: %v", err)
	}
	save(either, other, cy)
	if r := check("-receipts", "1"); !r.Compatible || len(r.Enabled) != 1 || r.Enabled[0].ID != d.Handoff.WaitFor[0].ID ||
		r.Receipts == nil || r.Receipts.Alphabet != 1 || len(r.Receipts.Groups) != 0 ||
		len(r.Receipts.Labels) != 1 || r.Receipts.Labels[0] != 0 ||
		len(r.Roster) != 2 || r.Roster[0].ID != "Cy" || len(r.Guard.Hold) != 0 || len(r.Routes) != 0 {
		t.Fatalf("wrong mixed history: %+v", r)
	}
}
