// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

type captureBatch struct {
	After   *int `json:"after"`
	Notices []struct {
		Token *uint64 `json:"token"`
		More  *bool   `json:"more"`
	} `json:"notices"`
}

// Receipt retains a notice's poll-time identity across later admissions.
type Receipt struct {
	Index int `json:"index"`
	Key
	More bool `json:"more"`
}

type CaptureReport struct {
	Fetched     int            `json:"fetched"`
	Pending     []Receipt      `json:"pending"`
	NextRelease *ReleaseDemand `json:"next_release,omitempty"`
	script      []string
}

// Terminals is nil when some borrower still needs a future capture.
// An empty, non-nil slice means the release is clear already.
type ReleaseDemand struct {
	Resource  string `json:"resource"`
	Terminals []int  `json:"terminals"`
	slot      lang.Resource
}

// Resolve physical tokens in capture order. The existing execution checker
// consumes the resulting CQEs in application delivery order.
func resolveCaptures(in *input) (*CaptureReport, error) {
	if in.Captures == nil {
		return nil, nil
	}
	report := &CaptureReport{Pending: []Receipt{}}
	active := make(map[uint64]Key)
	unreadMore := make(map[Key]int)
	var receipts []Receipt
	delivered := make(map[int]bool)
	batch := 0
	for gap := 0; gap <= len(in.Events); gap++ {
		for batch < len(in.Captures) {
			b := &in.Captures[batch]
			if b.After == nil || *b.After < gap || *b.After > len(in.Events) || b.Notices == nil {
				return nil, fmt.Errorf("capture batch %d requires an ordered event count and a notices array", batch+1)
			}
			if *b.After != gap {
				break
			}
			for i, notice := range b.Notices {
				if notice.Token == nil || notice.More == nil {
					return nil, fmt.Errorf("capture batch %d notice %d requires token and more", batch+1, i+1)
				}
				owner, ok := active[*notice.Token]
				if !ok {
					return nil, fmt.Errorf("capture batch %d notice %d: token %d has no active request", batch+1, i+1, *notice.Token)
				}
				receipts = append(receipts, Receipt{len(receipts), owner, *notice.More})
				report.script = append(report.script, fmt.Sprintf("(.fetch ⟨%d, %t⟩)", *notice.Token, *notice.More))
				if *notice.More {
					unreadMore[owner]++
				} else {
					delete(active, *notice.Token)
				}
			}
			batch++
		}
		if gap == len(in.Events) {
			break
		}
		e := &in.Events[gap]
		switch e.Kind {
		case "admit":
			if e.Token == nil || e.Generation == nil {
				return nil, fmt.Errorf("event %d (admit): require token and generation", gap+1)
			}
			if prior, ok := active[*e.Token]; ok {
				return nil, fmt.Errorf("event %d (admit): token still belongs to %v at capture", gap+1, prior)
			}
			q := Key{Token: *e.Token, Generation: *e.Generation}
			active[q.Token] = q
			report.script = append(report.script, "(.admit "+leanKey(q)+")")
		case "cqe":
			if e.Capture == nil || e.Token != nil || e.Generation != nil || e.More != nil {
				return nil, fmt.Errorf("event %d (cqe): supply a capture index as the sole request field", gap+1)
			}
			i := *e.Capture
			if i < 0 || i >= len(receipts) || delivered[i] {
				return nil, fmt.Errorf("event %d (cqe): capture %d is unavailable for delivery", gap+1, i)
			}
			r := &receipts[i]
			if r.More {
				unreadMore[r.Key]--
			} else if unreadMore[r.Key] > 0 {
				return nil, fmt.Errorf("event %d (cqe): terminal for %v precedes an unread intermediate completion", gap+1, r.Key)
			}
			e.Token, e.Generation, e.More, e.Capture = &r.Token, &r.Generation, &r.More, nil
			delivered[i] = true
			report.script = append(report.script, fmt.Sprintf("(.deliver %d)", i))
		}
	}
	report.Fetched = len(receipts)
	for _, r := range receipts {
		if !delivered[r.Index] {
			report.Pending = append(report.Pending, r)
		}
	}
	return report, nil
}

func (r *CaptureReport) releaseDemand(slot lang.Resource, live []Key, loans map[Key][]lang.Resource) *ReleaseDemand {
	terminal := make(map[Key]int)
	for _, receipt := range r.Pending {
		if !receipt.More {
			terminal[receipt.Key] = receipt.Index
		}
	}
	row := &ReleaseDemand{Resource: slot.Name, Terminals: []int{}, slot: slot}
	for q := range borrowers(live, loans, slot) {
		i, ok := terminal[q]
		if !ok {
			row.Terminals = nil
			break
		}
		row.Terminals = append(row.Terminals, i)
	}
	return row
}

func writeCaptures(b *strings.Builder, r *CaptureReport, machine string) {
	if r == nil {
		return
	}
	writeCaptureEvents(b, r, machine)
	if row := r.NextRelease; row != nil {
		writeReleaseDemand(b, row)
	}
}

func writeCaptureEvents(b *strings.Builder, r *CaptureReport, machine string) {
	pending := list(r.Pending, func(c Receipt) string {
		return fmt.Sprintf("(%d, .cqe %s %t)", c.Index, leanKey(c.Key), c.More)
	})
	fmt.Fprintf(b, "def physical : List CompletionBatch.Capture.Input := [%s]\n", strings.Join(r.script, ", "))
	fmt.Fprintf(b, "def unread : List (Nat × Lifetime.Event) := %s\n", pending)
	fmt.Fprintf(b, "theorem captured : CompletionBatch.Capture.evidence physical =\n  some (((events.flatMap %s.Event.lifetimes).filter CompletionBatch.Capture.correlated), unread) := by decide\n", machine)
	b.WriteString("#print axioms captured\n")
}

func (row *ReleaseDemand) leanTerminals() string {
	if row.Terminals == nil {
		return "none"
	}
	return "some " + list(row.Terminals, func(i int) string { return fmt.Sprint(i) })
}

func writeReleaseDemand(b *strings.Builder, row *ReleaseDemand) {
	slot := lang.LeanResource(row.slot)
	fmt.Fprintf(b, "theorem release_demand :\n  (match finalState.source.program with | .seq (.release r) _ => some r | _ => none) = some %s ∧\n  CapturedRelease.demand loans finalState.lifetime.live %s (CapturedRelease.terminalAt unread) = %s := by decide\n", slot, slot, row.leanTerminals())
	b.WriteString("#print axioms release_demand\n")
}
