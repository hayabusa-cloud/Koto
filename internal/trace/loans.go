// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"cmp"
	"fmt"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// LoanRow describes one observed request across the entire recording.
// Possible is the union of all explanations, Required their intersection.
type LoanRow struct {
	Key
	Possible []string `json:"possible"`
	Required []string `json:"required"`
}

// Inventory records the inferred loans of each admitted request in declaration order.
type Inventory struct {
	Rows      []LoanRow `json:"rows"`
	samples   [][]lang.Resource
	resources map[string]lang.Resource
}

// inferLoans runs after capture resolution. Ordinary replay still checks
// freshness, event order, the source and ownership against the derived table.
func inferLoans(in *input, owner []ownerEvent, busy [][]string, resources map[string]lang.Resource, loans map[Key][]lang.Resource) (*Inventory, error) {
	n := len(in.Events)
	if owner != nil {
		n = len(owner)
	}
	eventAt := func(i int) event {
		if owner != nil {
			return owner[i].event
		}
		return in.Events[i]
	}
	if len(busy) != n+1 {
		return nil, fmt.Errorf("busy requires an initial reading and one after each event in the owner history")
	}
	out := &Inventory{resources: resources, Rows: []LoanRow{}, samples: make([][]lang.Resource, len(busy))}

	// A key can borrow a resource exactly when the uninterrupted run
	// of busy readings at admission extends to its last live cut.
	type run struct{ first, last int }
	runs := make(map[lang.Resource]run)
	last := make(map[Key]int)
	changes := make([]Key, len(busy))
	for i := len(busy) - 1; i >= 0; i-- {
		for _, name := range busy[i] {
			r, ok := resources[name]
			if !ok {
				return nil, fmt.Errorf("busy[%d]: unknown resource %q", i, name)
			}
			span, seen := runs[r]
			if seen && span.first == i {
				return nil, fmt.Errorf("busy[%d]: duplicate resource %q", i, name)
			}
			if !seen || span.first != i+1 {
				span.last = i
			}
			span.first = i
			runs[r] = span
			out.samples[i] = append(out.samples[i], r)
		}
		if i == 0 {
			break
		}
		e := eventAt(i - 1)
		if e.Kind != "admit" && !(e.Kind == "cqe" && e.More != nil && !*e.More) {
			continue
		}
		if e.Token == nil || e.Generation == nil {
			return nil, fmt.Errorf("event %d: missing request identity", i)
		}
		q := Key{Token: *e.Token, Generation: *e.Generation}
		if _, ok := loans[q]; !ok {
			return nil, fmt.Errorf("event %d: undeclared request %v", i, q)
		}
		changes[i] = q
		if e.Kind == "cqe" {
			last[q] = i - 1
			continue
		}
		end, done := last[q]
		if !done {
			end = n
		}
		var row []lang.Resource
		for _, r := range out.samples[i] {
			if runs[r].last >= end {
				row = append(row, r)
			}
		}
		slices.SortFunc(row, func(a, b lang.Resource) int { return cmp.Compare(a.ID, b.ID) })
		loans[q] = row
	}

	// A lone candidate at any cut is necessary. If a reading has no
	// candidate, even the greatest fixed table cannot explain it.
	users := make(map[lang.Resource]map[Key]bool)
	required := make(map[Key]map[lang.Resource]bool)
	for i, sample := range out.samples {
		if q := changes[i]; q.Valid() {
			if eventAt(i-1).Kind == "admit" {
				required[q] = make(map[lang.Resource]bool)
				for _, r := range loans[q] {
					if users[r] == nil {
						users[r] = make(map[Key]bool)
					}
					users[r][q] = true
				}
			} else {
				for _, r := range loans[q] {
					delete(users[r], q)
				}
			}
		}
		for _, r := range sample {
			switch len(users[r]) {
			case 0:
				return nil, fmt.Errorf("busy[%d]: no fixed loan assignment explains %q", i, r.Name)
			case 1:
				for q := range users[r] {
					required[q][r] = true
				}
			}
		}
	}
	for _, req := range in.Requests {
		q := req.Key
		if need, seen := required[q]; seen {
			row := LoanRow{q, resourceNames(loans[q]), []string{}}
			for _, r := range loans[q] {
				if need[r] {
					row.Required = append(row.Required, r.Name)
				}
			}
			out.Rows = append(out.Rows, row)
		}
	}
	return out, nil
}

func (m *Inventory) writeProof(b *strings.Builder, separate bool) {
	samples := list(m.samples, func(rs []lang.Resource) string { return list(rs, lang.LeanResource) })
	fmt.Fprintf(b, "def samples : LoanInference.Samples := %s\n", samples)
	if separate {
		b.WriteString("def readings := LoanInference.expand events samples\n")
	} else {
		b.WriteString("def readings := samples\n")
	}
	fmt.Fprintf(b, "def requiredRows : List (Lifetime.Key × List Sequence.Resource) := %s\n", list(m.Rows, func(row LoanRow) string {
		return fmt.Sprintf("(%s, %s)", leanKey(row.Key), list(row.Required, func(name string) string {
			return lang.LeanResource(m.resources[name])
		}))
	}))
	b.WriteString(`def required : Lifetime.Loans := fun k => (requiredRows.lookup k).getD []
theorem inventory : LoanInference.Checked spec.owned events readings loans required := by decide +kernel
theorem borrower {k : Lifetime.Key} {x : Sequence.Resource}
    (seen : LoanInference.Seen (LoanInference.cuts [] events readings) k) :
    (x ∈ loans k ↔ ∃ u, LoanInference.Explains (LoanInference.cuts [] events readings) u ∧ x ∈ u k) ∧
    (x ∈ required k ↔ ∀ u, LoanInference.Explains (LoanInference.cuts [] events readings) u → x ∈ u k) :=
  LoanInference.rows inventory seen
theorem clearance : LoanInference.Clearance spec code slots loans events readings :=
  LoanInference.release_at checked schema dispatch settlement inventory.2.2.1
theorem every_table {u : Lifetime.Loans}
    (explains : LoanInference.Explains (LoanInference.cuts [] events readings) u) :
    Role.Recursive.Executes spec entries u events finalHost ∧
      LoanInference.Clearance spec code slots u events readings :=
  LoanInference.execution checked schema dispatch settlement inventory.1 inventory.2.2.1 explains
#print axioms borrower
#print axioms clearance
#print axioms every_table
`)
	if separate {
		b.WriteString(`theorem every_interleaving {u : Lifetime.Loans} {fs : List BranchExecution.Event}
    (same : Role.Sites.Same events fs)
    (explains : LoanInference.Explains (LoanInference.cuts [] events readings) u) :
    Role.Recursive.Executes spec entries u fs finalHost ∧
      LoanInference.Clearance spec code slots u fs (LoanInference.expand fs samples) :=
  LoanInference.independent (bs := samples) checked schema dispatch settlement
    (by decide +kernel) inventory.2.2.1 same explains
#print axioms every_interleaving
`)
	}
}
