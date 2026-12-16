// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"slices"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// CheckPortUpdates derives the certificate for a finite report problem at
// the final cursor of this history. The issuer of each loan stays in place.
func CheckPortUpdates(p *lang.Protocol, input, data, updates []byte) (PortResult, error) {
	if len(updates) == 0 {
		return PortResult{}, fmt.Errorf("empty update specification")
	}
	return checkPort(p, input, data, updates)
}

type turn struct {
	Inputs []uint32 `json:"inputs"`
	Kept   *uint32  `json:"kept"`
}

type packetBudget struct {
	Key
	Symbols uint32 `json:"symbols"`
}

func receivedSizes(p *lang.Protocol, position int) []uint32 {
	var sizes []uint32
	for _, a := range p.Code[:position] {
		if a.Op == "recv" {
			sizes = append(sizes, a.Size)
		}
	}
	return sizes
}

func (r *PortResult) writeUpdates(b *strings.Builder, p *lang.Protocol, data []byte) error {
	var spec struct {
		Format   string         `json:"format"`
		Tags     uint32         `json:"tags"`
		Turns    []turn         `json:"turns"`
		Requests []packetBudget `json:"requests"`
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&spec); err != nil {
		return fmt.Errorf("update specification: %w", err)
	}
	if dec.Decode(new(any)) != io.EOF || spec.Format != "koto/updates/1" || spec.Tags == 0 ||
		len(spec.Turns) == 0 || spec.Requests == nil {
		return fmt.Errorf("expected one koto/updates/1 specification with positive tags, turns and a request list")
	}
	sizes := receivedSizes(p, r.Position)
	recorded := false
	seen := make(map[string]bool)
	turns := make([]string, len(spec.Turns))
	for i, t := range spec.Turns {
		if t.Kept == nil || t.Inputs == nil || len(t.Inputs) != len(sizes) {
			return fmt.Errorf("turn %d needs kept and %d received ranks", i, len(sizes))
		}
		for j, x := range t.Inputs {
			if x >= sizes[j] {
				return fmt.Errorf("turn %d: rank %d outside receive %d", i, x, j)
			}
		}
		inputs := list(t.Inputs, func(x uint32) string { return strconv.FormatUint(uint64(x), 10) })
		if seen[inputs] {
			return fmt.Errorf("turn %d repeats received ranks", i)
		}
		seen[inputs] = true
		recorded = recorded || slices.Equal(t.Inputs, r.Data)
		turns[i] = fmt.Sprintf("(%s,%d)", inputs, *t.Kept)
	}
	if !recorded {
		return fmt.Errorf("turns omit the recorded inputs")
	}
	missing := make(map[Key]bool)
	for _, q := range r.Live {
		missing[q] = true
	}
	for _, q := range spec.Requests {
		if !missing[q.Key] || q.Symbols == 0 {
			return fmt.Errorf("expected one positive packet budget per live request, got %v", q)
		}
		delete(missing, q.Key)
	}
	if len(missing) != 0 {
		return fmt.Errorf("missing packet budgets for %d live requests", len(missing))
	}
	b.WriteString(p.StorageCertificate())
	requests := list(spec.Requests, func(q packetBudget) string {
		return fmt.Sprintf("(%s,%d)", leanKey(q.Key), q.Symbols)
	})
	fmt.Fprintf(b, "def spec : Cut.Handoff.Specification := ⟨%d,[%s],%s⟩\n", spec.Tags, strings.Join(turns, ","), requests)
	b.WriteString(`theorem population : spec.accepts endpoint loans events finalState = true := by decide
#print axioms population
theorem rejected : spec.solution loans finalState = none ↔
    ¬ ∃ e, Cut.Handoff.Menu.Admits (spec.problem finalState) loans spec.tags spec.symbols spec.kept e :=
  spec.refusal loans finalState
#print axioms rejected
theorem coverage (done : List Lifetime.Key) :
    Cut.Handoff.Robust (spec.problem finalState)
      (Cut.Handoff.Menu.report (spec.problem finalState) loans done) loans finalState
      finalState.ledger.live ↔ (spec.menu loans finalState).needed ⊆ done :=
  Cut.Handoff.Menu.coverage (spec.problem finalState) loans spec.tags spec.symbols spec.kept done
#print axioms coverage
theorem delivered {e} (found : spec.solution loans finalState = some e) :
    Cut.Handoff.Menu.Admits (spec.problem finalState) loans spec.tags spec.symbols spec.kept e ∧
    ∀ prior batch, prior ⊆ finalState.ledger.live → batch ⊆ finalState.ledger.live → ∀ x,
      Cut.Handoff.Menu.deliver (spec.problem finalState) loans spec.kept storage
        (spec.machine endpoint events storage) e prior batch
        (Cut.Handoff.Menu.report (spec.problem finalState) loans prior x) (spec.kept x)
        (Cut.Handoff.Update.key storage (spec.machine endpoint events storage x)) =
          some (Cut.Handoff.Menu.report (spec.problem finalState) loans (prior ++ batch) x) :=
  spec.delivered endpoint loans events finalState storage population allocation found
#print axioms delivered
def updateBytes : ByteArray := `)
	lang.WriteSourceBytes(b, string(data))
	b.WriteString("\ndef main := spec.write endpoint loans events finalState storage checkHistory updateBytes\n")
	return nil
}
