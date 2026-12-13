// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"encoding/json"
	"fmt"
	"os"
	"slices"

	"code.hybscloud.com/koto/internal/verify"
)

// Applied describes the end of the installed plan's log. Rollout, when
// present, describes the proposed rules and any later commits.
type Applied struct {
	PlanSHA256 string           `json:"plan_sha256"`
	LogSHA256  string           `json:"log_sha256"`
	Remaining  int              `json:"remaining"`
	Enabled    []discoveryEvent `json:"enabled"`
	Roster     []Offer          `json:"roster,omitempty"`
	// PublicationsFirst tests whether a replacement can drop all waits.
	// Enabled always describes the installed plan.
	PublicationsFirst PeerDecision `json:"publications_first"`
	Rollout           *Rollout     `json:"rollout,omitempty"`

	raw    []byte
	events []discoveryEvent
	book   []Offer
	peak   []Offer
}

type appliedLog struct {
	Format     string           `json:"format"`
	PlanSHA256 string           `json:"plan_sha256"`
	Events     []discoveryEvent `json:"events"`
}

type rolloutLog struct {
	appliedLog
	Plans           []Handoff        `json:"plans"`
	Commits         []discoveryEvent `json:"commits"`
	SnapshotSources []discoveryEvent `json:"snapshot_sources,omitempty"`
}

func (p discoveryPolicy) applyLog(path, digest string, plan *Handoff, host string, kinds map[string]offerKind) (*Applied, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var header struct{ Format string }
	if err := json.Unmarshal(raw, &header); err != nil {
		return nil, fmt.Errorf("%s: %w", path, err)
	}
	var log rolloutLog
	switch header.Format {
	case "koto/applied/1":
		err = decodeJSON(path, raw, &log.appliedLog)
	case "koto/rollout/1":
		err = decodeJSON(path, raw, &log)
	default:
		return nil, fmt.Errorf("%s: expected koto/applied/1 or koto/rollout/1", path)
	}
	if err != nil {
		return nil, err
	}
	if log.Events == nil {
		return nil, fmt.Errorf("%s: expected %s with an events array", path, header.Format)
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
	peak := plan.publicationsFirst(book, log.Events)
	a := &Applied{
		PlanSHA256: digest, LogSHA256: verify.Digest(raw),
		Remaining: len(p.Handoff) - len(log.Events),
		Enabled:   enabled, Roster: roster(book),
		PublicationsFirst: p.decide(host, kinds, roster(peak), false),
		raw:               raw, events: log.Events, book: book, peak: peak,
	}
	if log.Format == "koto/rollout/1" {
		a.Rollout, err = p.rollout(host, kinds, plan, log)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", path, err)
		}
	}
	return a, nil
}

// Every ID changes once. Install just the pending publications, newest
// first, in the replay book. A spare replaces its occupied ticket.
func (h *Handoff) publicationsFirst(book []Offer, applied []discoveryEvent) []Offer {
	pending := make(map[string]bool)
	for _, t := range h.updates {
		if t.Kind != "" {
			pending[t.ID] = true
		}
	}
	for _, e := range applied {
		delete(pending, e.ID)
	}
	if len(pending) == 0 {
		return book
	}
	peak := make([]Offer, 0, len(book)+len(pending))
	for _, t := range slices.Backward(h.updates) {
		if pending[t.ID] {
			peak = append(peak, t)
		}
	}
	for _, t := range book {
		if !pending[t.ID] {
			peak = append(peak, t)
		}
	}
	return peak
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
