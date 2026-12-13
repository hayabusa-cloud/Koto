// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"slices"

	"code.hybscloud.com/koto/internal/verify"
)

// Applied describes the last visible roster and the changes enabled
// there. Current still describes the roster used to select the plan.
type Applied struct {
	PlanSHA256 string           `json:"plan_sha256"`
	LogSHA256  string           `json:"log_sha256"`
	Remaining  int              `json:"remaining"`
	Enabled    []discoveryEvent `json:"enabled"`
	Roster     []Offer          `json:"roster,omitempty"`

	raw    []byte
	events []discoveryEvent
	book   []Offer
}

func (p discoveryPolicy) applyLog(path, digest string, plan *Handoff, kinds map[string]offerKind) (*Applied, error) {
	var log struct {
		Format     string           `json:"format"`
		PlanSHA256 string           `json:"plan_sha256"`
		Events     []discoveryEvent `json:"events"`
	}
	raw, err := readJSON(path, &log)
	if err != nil {
		return nil, err
	}
	if log.Format != "koto/applied/1" || log.Events == nil {
		return nil, fmt.Errorf("%s: expected koto/applied/1 with an events array", path)
	}
	if log.PlanSHA256 != digest {
		return nil, fmt.Errorf("%s: plan_sha256 differs from the handoff certificate", path)
	}
	enabled, err := plan.checkOrder(p.Handoff, log.Events)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", path, err)
	}
	p.Events = slices.Concat(p.Events, log.Events)
	book, err := p.replay(kinds)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", path, err)
	}
	return &Applied{
		PlanSHA256: digest, LogSHA256: verify.Digest(raw),
		Remaining: len(p.Handoff) - len(log.Events),
		Enabled:   enabled, Roster: roster(book),
		raw: raw, events: log.Events, book: book,
	}, nil
}

// checkOrder returns the changes the host can now apply in any order.
// Match the entire event before removing its ID from this batch.
func (h *Handoff) checkOrder(proposed, log []discoveryEvent) ([]discoveryEvent, error) {
	pending := make(map[string]discoveryEvent, len(proposed))
	for _, e := range proposed {
		pending[e.ID] = e
	}
	held := make(map[string]bool, len(h.Hold))
	for _, e := range h.Hold {
		held[e.ID] = true
	}
	// The first missing withdrawal can only move forward. A later
	// withdrawal may already be visible when we reach it.
	wait := h.WaitFor
	for i, e := range log {
		if want, ok := pending[e.ID]; !ok || e != want {
			return nil, fmt.Errorf("event %d: %q generation %d does not match a pending change", i+1, e.ID, e.Generation)
		}
		if len(wait) > 0 && held[e.ID] {
			return nil, fmt.Errorf("event %d: %q must wait for %q generation %d", i+1, e.ID, wait[0].ID, wait[0].Generation)
		}
		delete(pending, e.ID)
		for len(wait) > 0 {
			if _, missing := pending[wait[0].ID]; missing {
				break
			}
			wait = wait[1:]
		}
	}
	enabled := make([]discoveryEvent, 0, len(pending))
	for _, e := range proposed {
		if _, ok := pending[e.ID]; ok && (len(wait) == 0 || !held[e.ID]) {
			enabled = append(enabled, e)
		}
	}
	return enabled, nil
}
