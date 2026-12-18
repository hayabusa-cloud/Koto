// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestTransportSyntax(t *testing.T) {
	path := filepath.Join(t.TempDir(), "calls.json")
	for _, bad := range []string{`null`, `[null]`, `[["retry",-1]]`, `[["call",null]]`, `[["arrive",0,1]]`, `[["close"]]`, `[["switch","0"]]`} {
		writeLog(t, path, strings.Replace(portLog(t), `"roles"`, `"transport":`+bad+`,"roles"`, 1))
		if _, _, err := link.PreparePortCut(portPair, path, 2); err == nil || !strings.Contains(err.Error(), "transport") {
			t.Fatalf("transport %s: %v", bad, err)
		}
	}
}

func TestTransportReplay(t *testing.T) {
	requireLinkLean(t)
	raw, err := os.ReadFile("../../examples/ports/routes.json")
	if err != nil {
		t.Fatal(err)
	}
	// All roles have returned. The previous provider still owns the lost
	// copy, even though its replacement was delivered and settled.
	path := filepath.Join(t.TempDir(), "calls.json")
	writeLog(t, path, strings.Replace(string(raw), `, ["settle",2]`, "", 1))
	report, cert, err := link.PreparePortCut(portPair, path, 2)
	if err != nil {
		t.Fatal(err)
	}
	if !report.Execution.Complete || !report.Execution.HasTransport {
		t.Fatal("missing transport or incomplete execution")
	}

	// Exercise the actual projected program, including the delegated ticket.
	cert += `
example : Transport.replay routing rows (wire.drop 1) = none := by decide
example : Transport.replay routing rows (wire.set 2 (.arrive 0 ⟨0,5⟩)) = none := by decide
example : Transport.replay routing rows (wire.set 2 (.arrive 0 ⟨1,6⟩)) = none := by decide
example : Transport.replay routing rows (wire.set 2 (.settle 0)) = none := by decide
example : Transport.replay routing rows (wire.set 4 (.switch [])) = none := by decide
example : Transport.replay routing rows (wire.set 7 (.arrive 1 ⟨1,2⟩)) = none := by decide
example : Transport.replay routing rows (wire.set 12 (.switch [0])) = none := by decide
example : Transport.replay routing rows (wire.set 13 (.retry 3)) = none := by decide
example : Transport.replay routing rows (wire.set 15 (.arrive 2 ⟨2,2⟩)) = none := by decide
example : Transport.replay routing rows (wire ++ [.settle 3]) = none := by decide
`
	data, _, err := verify.RenderTransport(t.Context(), cert, portPair, path)
	if err != nil {
		t.Fatal(err)
	}
	var result struct {
		Route, Copies, Consumed int
		Peak                    int   `json:"peak_loans"`
		Required                []int `json:"required_owners"`
		Loans                   []struct{ Copy, Owner int }
		Continuation            json.RawMessage
	}
	if err := json.Unmarshal(data, &result); err != nil {
		t.Fatal(err)
	}
	if result.Continuation != nil || result.Route != 2 || result.Copies != 4 || result.Consumed != 3 || result.Peak != 2 ||
		len(result.Required) != 1 || result.Required[0] != 1 || len(result.Loans) != 1 ||
		result.Loans[0].Copy != 2 || result.Loans[0].Owner != 1 {
		t.Fatalf("residual %s", data)
	}

	// A different executable trace can satisfy every theorem above. Its
	// event list must still match the bytes reopened by Lean.
	changed := strings.Replace(cert, ".switch [0],.settle 0", ".switch [0,1],.settle 0", 1)
	if _, _, err := verify.RenderTransport(t.Context(), changed, portPair, path); err == nil || !strings.Contains(err.Error(), "transport observations differ") {
		t.Fatalf("altered trace: %v", err)
	}
}

func TestTransportCut(t *testing.T) {
	requireLinkLean(t)
	// The table has sent the last reply. The player has not received it.
	path := filepath.Join(t.TempDir(), "calls.json")
	wire := `[["call",0],["call",0],["arrive",0,0,6],["call",1],["settle",0],
        ["call",0],["arrive",1,1,1],["call",1],["settle",1],["call",1],["drop",2]]`
	writeLog(t, path, strings.Replace(portPrefix(t, 8, 5), `"roles"`, `"transport":`+wire+`,"roles"`, 1))
	_, cert, err := link.PreparePortCut(portPair, path, 2)
	if err != nil {
		t.Fatal(err)
	}
	cert += `
private def canFinish (prefixEvents future : List Transport.Event) : Bool :=
  (do
    let s ← Transport.replay routing rows prefixEvents
    let p ← Transport.program routing rows
    let t ← Transport.run p s future
    guard (t.pc = [5,5] ∧ t.consumed.length = 3 ∧ t.loans = [])
    return t).isSome

def closeRound : List Transport.Event := [.call 0,.call 0,.call 1,.call 1,.settle 2]
example : canFinish wire closeRound = false := by decide
example : canFinish (wire.set 10 (.arrive 2 ⟨2,2⟩)) closeRound = true := by decide
example : canFinish wire ([.switch [0],.retry 2,.arrive 3 ⟨2,2⟩,.settle 3] ++ closeRound) = true := by decide
example : canFinish wire ([.switch [],.retry 2,.arrive 3 ⟨2,2⟩,.settle 3] ++ closeRound) = false := by decide
`
	data, _, err := verify.RenderTransport(t.Context(), cert, portPair, path)
	if err != nil {
		t.Fatal(err)
	}
	peak, plan := readContinuation(t, data)
	const want = `[["switch",0],["retry",2],["arrive",3,2,2],["settle",3],["call",0],["call",1],["call",0],["call",1]]`
	if peak != 1 || plan.Peak != 2 || plan.Positions != [2]int{5, 5} || string(plan.Events) != want {
		t.Fatalf("lost reply: %s", data)
	}

	// The proposal can replace the rest of the recorded delivery trace.
	// The endpoint calls stay unchanged. The old owner still owes copy 2.
	full := strings.TrimSuffix(wire, "]") + "," + string(plan.Events[1:])
	writeLog(t, path, strings.Replace(portLog(t), `"roles"`, `"transport":`+full+`,"roles"`, 1))
	_, replay, err := link.PreparePortCut(portPair, path, 2)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := verify.CheckPortLink(t.Context(), replay, portPair, path); err != nil {
		t.Fatal(err)
	}
}

func TestTransportStopsAtEndpointLoan(t *testing.T) {
	requireLinkLean(t)
	// The copy carrying the player's move can arrive. Request 7 still
	// borrows the player's slot, so the next delegation must wait.
	path := filepath.Join(t.TempDir(), "calls.json")
	writeLog(t, path, strings.Replace(portPrefix(t, 3, 0), `"roles"`, `"transport":[["call",0],["call",0]],"roles"`, 1))
	_, cert, err := link.PreparePortCut(portPair, path, 2)
	if err != nil {
		t.Fatal(err)
	}
	data, _, err := verify.RenderTransport(t.Context(), cert, portPair, path)
	if err != nil {
		t.Fatal(err)
	}
	peak, plan := readContinuation(t, data)
	const want = `[["switch",0],["arrive",0,0,6],["call",1]]`
	if peak != 1 || plan.Peak != 1 || plan.Positions != [2]int{2, 1} || string(plan.Events) != want {
		t.Fatalf("crossed an endpoint loan or retried a pending copy: %s", data)
	}
}

type continuation struct {
	Peak      int `json:"minimum_peak_loans"`
	Positions [2]int
	Events    json.RawMessage
}

func readContinuation(t *testing.T, data []byte) (int, continuation) {
	t.Helper()
	var result struct {
		Peak         int `json:"peak_loans"`
		Continuation continuation
	}
	if err := json.Unmarshal(data, &result); err != nil {
		t.Fatal(err)
	}
	return result.Peak, result.Continuation
}
