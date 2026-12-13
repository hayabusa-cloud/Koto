// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"slices"
)

// Rollout checks a family of rules at the installed plan's visible prefix.
// On success the roster, guard, notice routes and next events are those after commits.
type Rollout struct {
	Compatible bool              `json:"compatible"`
	Conflict   *RolloutConflict  `json:"conflict,omitempty"`
	Guard      *PublicationGuard `json:"guard,omitempty"`
	Routes     []NoticeRoute     `json:"routes,omitempty"`
	Receipts   *ReceiptTable     `json:"receipts,omitempty"`
	Enabled    []discoveryEvent  `json:"enabled"`
	Roster     []Offer           `json:"roster,omitempty"`

	plans           []Handoff
	commits         []discoveryEvent
	snapshotSources []discoveryEvent
	book            []Offer
	cuts            [][]string
}

type RolloutConflict struct {
	Events      []discoveryEvent `json:"events"`
	Roster      []Offer          `json:"roster"`
	Alternative *Assignment      `json:"alternative"`
}

// PublicationGuard releases all held changes as soon as one whole
// alternative has been observed. An empty alternative is already met.
type PublicationGuard struct {
	Hold       []discoveryEvent   `json:"hold"`
	WaitForAny [][]discoveryEvent `json:"wait_for_any"`
}

// NoticeRoute lists the pending publications that can ask about this
// withdrawal under at least one plan, including a stricter alternative.
type NoticeRoute struct {
	Withdrawal   discoveryEvent   `json:"withdrawal"`
	Publications []discoveryEvent `json:"publications"`
}

func outstanding(need []discoveryEvent, seen map[discoveryEvent]bool) []discoveryEvent {
	out := make([]discoveryEvent, 0, len(need))
	for _, e := range need {
		if !seen[e] {
			out = append(out, e)
		}
	}
	return out
}

func (log rolloutLog) released(seen map[discoveryEvent]bool) bool {
next:
	for _, plan := range log.Plans {
		for _, e := range plan.WaitFor {
			if !seen[e] {
				continue next
			}
		}
		return true
	}
	return false
}

// Keep the first occurrence of each minimal set, preserving plan order.
func (log rolloutLog) alternatives(seen map[discoveryEvent]bool) [][]discoveryEvent {
	contains := func(a, b []discoveryEvent) bool {
		for _, e := range b {
			if !slices.Contains(a, e) {
				return false
			}
		}
		return true
	}
	var basis [][]discoveryEvent
	for _, plan := range log.Plans {
		need := outstanding(plan.WaitFor, seen)
		if slices.ContainsFunc(basis, func(b []discoveryEvent) bool { return contains(need, b) }) {
			continue
		}
		basis = slices.DeleteFunc(basis, func(b []discoveryEvent) bool { return contains(b, need) })
		basis = append(basis, need)
	}
	return basis
}

// Keep each plan's waits at every publication it holds. The combined
// guard needs only the count. A publisher choosing a plan needs the waits.
type holdsByPublication map[discoveryEvent][][]discoveryEvent

func (log rolloutLog) checkPlans(publication map[discoveryEvent]bool) (holdsByPublication, error) {
	if len(log.Plans) == 0 || log.Commits == nil {
		return nil, fmt.Errorf("rollout requires a nonempty plans array and a commits array")
	}
	holds := make(holdsByPublication)
	for i, g := range log.Plans {
		if g.WaitFor == nil || g.Hold == nil {
			return nil, fmt.Errorf("plan %d requires wait_for and hold arrays", i+1)
		}
		used := make(map[discoveryEvent]bool)
		for _, e := range g.WaitFor {
			if pub, ok := publication[e]; !ok || pub || used[e] {
				return nil, fmt.Errorf("plan %d: expected a distinct withdrawal for %q generation %d", i+1, e.ID, e.Generation)
			}
			used[e] = true
		}
		for _, e := range g.Hold {
			if !publication[e] || used[e] {
				return nil, fmt.Errorf("plan %d: expected a distinct publication for %q generation %d", i+1, e.ID, e.Generation)
			}
			used[e] = true
			holds[e] = append(holds[e], g.WaitFor)
		}
	}
	return holds, nil
}

// Visit destinations first so repeated edges from different plans are
// adjacent in each row. Both axes follow proposal order.
func (holds holdsByPublication) routes(proposed []discoveryEvent, seen map[discoveryEvent]bool) []NoticeRoute {
	targets := make(map[discoveryEvent][]discoveryEvent)
	for _, z := range proposed {
		if seen[z] {
			continue
		}
		for _, waits := range holds[z] {
			for _, u := range waits {
				row := targets[u]
				if !seen[u] && (len(row) == 0 || row[len(row)-1] != z) {
					targets[u] = append(row, z)
				}
			}
		}
	}
	var routes []NoticeRoute
	for _, u := range proposed {
		if row := targets[u]; len(row) != 0 {
			routes = append(routes, NoticeRoute{Withdrawal: u, Publications: row})
		}
	}
	return routes
}

// Each event can use any one plan. Before the first complete release,
// only publications held by every plan must wait.
func (p discoveryPolicy) rollout(host string, kinds map[string]offerKind, batch *Handoff, log rolloutLog) (*Rollout, error) {
	publication := make(map[discoveryEvent]bool, len(p.Handoff))
	for i, e := range p.Handoff {
		publication[e] = batch.updates[i].Kind != ""
	}
	holds, err := log.checkPlans(publication)
	if err != nil {
		return nil, err
	}
	seen := make(map[discoveryEvent]bool, len(p.Handoff))
	for _, e := range log.Events {
		seen[e] = true
	}
	held := func(e discoveryEvent) bool { return len(holds[e]) == len(log.Plans) }
	var opening, all []discoveryEvent
	for _, e := range p.Handoff {
		if publication[e] && !seen[e] {
			all = append(all, e)
			if !held(e) {
				opening = append(opening, e)
			}
		}
	}

	// p.Events already includes the installed prefix. At each possible
	// release, try every remaining publication before any extra withdrawal.
	r := &Rollout{plans: log.Plans, commits: log.Commits, snapshotSources: log.SnapshotSources}
	replay := func(more []discoveryEvent) ([]Offer, error) {
		q := p
		q.Events = slices.Concat(p.Events, more)
		return q.replay(kinds)
	}
	for i := range len(log.Plans) + 1 {
		more := opening
		if i != 0 {
			more = append(outstanding(log.Plans[i-1].WaitFor, seen), all...)
		}
		book, err := replay(more)
		if err != nil {
			return nil, err
		}
		d := p.decide(host, kinds, roster(book), false)
		if !d.Forced {
			if len(log.Commits) != 0 {
				return nil, fmt.Errorf("incompatible rollout cannot authorize commits")
			}
			r.book = book
			r.Conflict = &RolloutConflict{Events: more, Roster: d.Roster, Alternative: d.Alternative}
			return r, nil
		}
		r.cuts = append(r.cuts, d.Protected)
	}
	released := false
	for i, e := range log.Commits {
		if _, ok := publication[e]; !ok || seen[e] {
			return nil, fmt.Errorf("commit %d: %q generation %d does not match a pending change", i+1, e.ID, e.Generation)
		}
		if !released && held(e) {
			if !log.released(seen) {
				return nil, fmt.Errorf("commit %d: %q must wait for one complete plan", i+1, e.ID)
			}
			released = true
		}
		seen[e] = true
	}
	book, err := replay(log.Commits)
	if err != nil {
		return nil, err
	}
	r.Compatible, r.book, r.Roster = true, book, roster(book)
	r.Guard = &PublicationGuard{Hold: []discoveryEvent{}, WaitForAny: log.alternatives(seen)}
	r.Routes = holds.routes(p.Handoff, seen)
	released = len(r.Guard.WaitForAny[0]) == 0
	r.Enabled = make([]discoveryEvent, 0, len(p.Handoff)-len(seen))
	for _, e := range p.Handoff {
		if seen[e] {
			continue
		}
		if held(e) {
			r.Guard.Hold = append(r.Guard.Hold, e)
			if !released {
				continue
			}
		}
		r.Enabled = append(r.Enabled, e)
	}
	return r, nil
}
