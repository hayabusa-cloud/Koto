// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import "fmt"

// An owner reports physical events and the resource at each joint commit.
// Poll replies, including rejected releases, stay at the worker.
type ownerEvent struct {
	event
	Resource *string `json:"resource,omitempty"`
}

// roleHistory consumes the owner's private steps before the worker's,
// except where provider readings determine the order. Both parties
// have to name the same resource before either passes a release.
type roleHistory struct {
	events                []event
	owner                 []ownerEvent
	workerTime, ownerTime int
	blocks                []uint64
	returned              uint64
}

// Provider readings place each terminal before the first poll to see it.
// A successful send needs the matching admission immediately before it.
// frameSlot.check independently validates this entire proposed order.
func (h *roleHistory) ownerTurn(c *sourceCursor) bool {
	if len(h.owner) == 0 || h.owner[0].Kind == "release" {
		return false
	}
	if h.blocks == nil || len(h.events) == 0 {
		return true
	}
	if h.blocks[0] != h.returned {
		h.returned = h.blocks[0]
		return true
	}
	e := h.events[0]
	return h.owner[0].Kind == "admit" && e.Control != nil && *e.Control == "ok" &&
		!c.done() && c.action().Kind == "send"
}

func (h *roleHistory) next(c *sourceCursor) (event, error) {
	if h.owner == nil {
		e := h.events[0]
		h.events = h.events[1:]
		return e, nil
	}
	if h.ownerTurn(c) {
		e := h.owner[0]
		if e.Resource != nil || e.Kind == "poll" {
			return event{}, fmt.Errorf("owner_events requires physical events or releases, got %q", e.Kind)
		}
		h.owner = h.owner[1:]
		h.ownerTime++
		return e.event, nil
	}
	if len(h.events) == 0 {
		return event{}, fmt.Errorf("extra owner release after the last poll")
	}
	e := h.events[0]
	if e.Kind != "poll" {
		return event{}, fmt.Errorf("with owner_events, events must contain only polls")
	}
	h.events = h.events[1:]
	if h.blocks != nil {
		h.blocks = h.blocks[1:]
	}
	return e, nil
}

// Count the worker step and pair any release only after the offer matches.
func (h *roleHistory) workerPoll(c *sourceCursor, e event) error {
	if e.Control == nil || *e.Control != "ok" || c.action().Kind != "release" {
		h.workerTime++
		return nil
	}
	name := c.program.Resources[c.action().Resource].Name
	if len(h.owner) == 0 {
		return fmt.Errorf("missing owner release for %q", name)
	}
	mark := h.owner[0]
	if mark.Resource == nil || *mark.Resource != name || mark.event != (event{Kind: "release"}) {
		return fmt.Errorf("expected release of %q with no other fields", name)
	}
	h.owner = h.owner[1:]
	h.workerTime = max(h.workerTime, h.ownerTime) + 1
	h.ownerTime = h.workerTime
	return nil
}
