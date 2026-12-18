// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

// Translate only the trace syntax. Lean derives the packets and replays
// the transport against the same rows used for the endpoint proofs.
func writeTransport(b *strings.Builder, raw json.RawMessage) error {
	var events [][]json.RawMessage
	if err := json.Unmarshal(raw, &events); err != nil || events == nil {
		return fmt.Errorf("transport: expected an array of events")
	}
	b.WriteString("\ndef routing : Transport.Schedule := ⟨plan, messages, tickets⟩\ndef wire : List Transport.Event := [")
	for i, event := range events {
		term, err := transportEvent(event)
		if err != nil {
			return fmt.Errorf("transport event %d: %w", i, err)
		}
		if i != 0 {
			b.WriteByte(',')
		}
		b.WriteString(term)
	}
	b.WriteString(transportProof)
	return nil
}

func transportEvent(event []json.RawMessage) (string, error) {
	var op string
	if len(event) == 0 || json.Unmarshal(event[0], &op) != nil || op == "" {
		return "", fmt.Errorf("expected a transport operation")
	}
	args := make([]string, len(event)-1)
	for i, raw := range event[1:] {
		n, err := strconv.ParseUint(string(raw), 10, 64)
		if err != nil {
			return "", fmt.Errorf("%s expects unsigned integer arguments", op)
		}
		args[i] = strconv.FormatUint(n, 10)
	}
	switch op {
	case "switch":
		return ".switch [" + strings.Join(args, ",") + "]", nil
	case "arrive":
		if len(args) == 3 {
			return fmt.Sprintf(".arrive %s ⟨%s,%s⟩", args[0], args[1], args[2]), nil
		}
	case "call", "retry", "drop", "settle":
		if len(args) == 1 {
			return "." + op + " " + args[0], nil
		}
	default:
		return "", fmt.Errorf("unknown operation %q", op)
	}
	return "", fmt.Errorf("wrong number of arguments for %s", op)
}

const transportProof = `]
theorem transported : (Transport.replay routing rows wire).isSome = true := by decide
#print axioms transported
theorem transportContract {s : Transport.State} (h : Transport.replay routing rows wire = some s) :
    s.pc = observedPositions ∧ s.consumed.Nodup ∧ Transport.valid s :=
  ⟨(Transport.exact h).1.trans recorded, (Transport.exact h).2.1, Transport.custody h⟩
#print axioms transportContract
theorem application {s : Transport.State} (h : Transport.replay routing rows wire = some s) :
    ∃ p, Transport.program routing rows = some p ∧
      Transport.Plays p (Transport.view (Transport.start p)) (wire.filterMap Transport.observe)
        (Transport.view s) := Transport.replay_direct h
#print axioms application
#print axioms Transport.transfer
theorem continuation : (Transport.proposal routing rows wire rounds.flatten).isSome = true := by decide
#print axioms continuation
#print axioms Transport.proposal_exact
`
