// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"context"
	"fmt"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/verify"
)

type discoveryPolicy struct {
	Format  string           `json:"format"`
	Request string           `json:"request"`
	Accepts []string         `json:"accepts"`
	Kinds   []offerKind      `json:"kinds"`
	Events  []discoveryEvent `json:"events"`
	Handoff []discoveryEvent `json:"handoff"`
}

type offerKind struct {
	Name    string   `json:"name"`
	Accepts []string `json:"accepts"`
	Leave   string   `json:"leave"`
}

type discoveryEvent struct {
	Op         string `json:"op"`
	ID         string `json:"id"`
	Generation uint64 `json:"generation"`
	Kind       string `json:"kind,omitempty"`
}

// DiscoveryReport keeps the reference pair and the two quantifiers separate.
// Current concerns just the supplied prefix, including an explicitly empty one.
type DiscoveryReport struct {
	Report
	PolicySHA256 string        `json:"policy_sha256"`
	Request      string        `json:"request"`
	Host         string        `json:"host"`
	Policy       PeerDecision  `json:"policy"`
	Current      *PeerDecision `json:"current,omitempty"`
	Handoff      *Handoff      `json:"handoff,omitempty"`
	Applied      *Applied      `json:"applied,omitempty"`
}

type PeerDecision struct {
	Forced      bool        `json:"forced"`
	Protected   []string    `json:"protected,omitempty"`
	Roster      []Offer     `json:"roster,omitempty"`
	Alternative *Assignment `json:"alternative,omitempty"`
}

// Offer is one instance of the host template. A vacant offer has no client.
// Synthetic witnesses omit identity. Retired tickets stay out of the roster.
type Offer struct {
	ID         string `json:"id,omitempty"`
	Generation uint64 `json:"generation,omitempty"`
	Kind       string `json:"kind"`
	Vacant     bool   `json:"vacant"`
}

// Assignment lists host kinds. Others follows occupied slots in roster order.
type Assignment struct {
	First  string   `json:"first"`
	Others []string `json:"others"`
	Unused []string `json:"unused"`
}

// PrepareDiscovery specializes a communicating pair to a population policy.
// As for Prepare, only a successful replay of the certificate licenses output.
func PrepareDiscovery(network, input, applied string) (DiscoveryReport, string, error) {
	return PrepareDiscoveryWithReceipts(context.Background(), network, input, applied, ReceiptOptions{})
}

// PrepareDiscoveryWithReceipts also synthesizes a minimum shared reply
// when the caller supplies a positive key limit.
func PrepareDiscoveryWithReceipts(ctx context.Context, network, input, applied string, options ReceiptOptions) (DiscoveryReport, string, error) {
	limit := options.Limit
	if options.Followup && limit <= 0 {
		return DiscoveryReport{}, "", fmt.Errorf("-followup requires -receipts")
	}
	if limit < 0 || limit > 0 && applied == "" {
		return DiscoveryReport{}, "", fmt.Errorf("-receipts requires a positive key limit and -applied with a rollout log")
	}
	net, err := load(network)
	if err != nil {
		return DiscoveryReport{}, "", err
	}
	pair, pairProof, err := preparePairing(net)
	if err != nil {
		return DiscoveryReport{}, "", err
	}
	if len(pair.Participants) != 2 || len(pair.Messages) == 0 {
		return DiscoveryReport{}, "", fmt.Errorf("discovery requires two roles that exchange a message")
	}
	var p discoveryPolicy
	raw, err := readJSON(input, &p)
	if err != nil {
		return DiscoveryReport{}, "", err
	}
	if p.Format != "koto/discovery/1" {
		return DiscoveryReport{}, "", fmt.Errorf("%s: expected format koto/discovery/1", input)
	}
	client, host := pair.Participants[0].Name, pair.Participants[1].Name
	if p.Request == host {
		client, host = host, client
	}
	if p.Request != client {
		return DiscoveryReport{}, "", fmt.Errorf("%s: unknown request role %q", input, p.Request)
	}
	kinds, err := p.index(host)
	if err != nil {
		return DiscoveryReport{}, "", fmt.Errorf("%s: %w", input, err)
	}
	book, err := p.replay(kinds)
	if err != nil {
		return DiscoveryReport{}, "", fmt.Errorf("%s: %w", input, err)
	}
	pair.Format = "koto/discovery-result/1"
	result := DiscoveryReport{Report: pair, PolicySHA256: verify.Digest(raw), Request: client, Host: host}
	// Every kind can be occupied. A permitted spare of that kind already
	// ends any path reaching it, so we need just one representative.
	menu := make([]Offer, len(p.Kinds))
	for i, k := range p.Kinds {
		menu[i] = Offer{Kind: k.Name, Vacant: k.Leave == "spare"}
	}
	result.Policy = p.decide(host, kinds, menu, true)
	if p.Events != nil {
		live := p.decide(host, kinds, roster(book), false)
		result.Current = &live
	}
	if p.Handoff != nil {
		if result.Current == nil || !result.Current.Forced {
			return DiscoveryReport{}, "", fmt.Errorf("%s: handoff requires an events prefix with a forced peer", input)
		}
		result.Handoff, err = p.handoff(host, kinds, book)
		if err != nil {
			return DiscoveryReport{}, "", fmt.Errorf("%s: handoff: %w", input, err)
		}
	}
	if applied != "" && result.Handoff == nil {
		return DiscoveryReport{}, "", fmt.Errorf("-applied requires a handoff batch")
	}
	certificate := discoveryCertificate(pairProof, net, raw, p, result, book)
	if applied != "" {
		result.Applied, err = p.applyLog(applied, verify.Digest([]byte(certificate)), result.Handoff, host, kinds)
		if err != nil {
			return DiscoveryReport{}, "", err
		}
		r := result.Applied.Rollout
		if limit == 0 && r != nil && len(r.snapshotSources) != 0 {
			return DiscoveryReport{}, "", fmt.Errorf("snapshot_sources requires -receipts")
		}
		if limit > 0 {
			if r == nil || !r.Compatible {
				return DiscoveryReport{}, "", fmt.Errorf("-receipts requires a compatible rollout")
			}
			r.Receipts, err = deriveReceipts(ctx, r.Routes, r.snapshotSources, options)
			if err != nil {
				return DiscoveryReport{}, "", err
			}
		}
		certificate = discoveryCertificate(pairProof, net, raw, p, result, book)
	}
	return result, certificate, nil
}

func roster(book []Offer) []Offer {
	var room []Offer
	for _, t := range book {
		if t.Kind != "" {
			room = append(room, t)
		}
	}
	return room
}

func (p discoveryPolicy) index(host string) (map[string]offerKind, error) {
	kinds := make(map[string]offerKind, len(p.Kinds))
	for _, k := range p.Kinds {
		_, duplicate := kinds[k.Name]
		if duplicate || strings.TrimSpace(k.Name) == "" || k.Name == p.Request || k.Name == host {
			return nil, fmt.Errorf("empty, reserved or duplicate kind %q", k.Name)
		}
		if k.Leave != "retire" && k.Leave != "spare" {
			return nil, fmt.Errorf("kind %q needs a leave mode of retire or spare", k.Name)
		}
		kinds[k.Name] = k
	}
	for _, name := range p.Accepts {
		if _, ok := kinds[name]; !ok {
			return nil, fmt.Errorf("request %q accepts unknown kind %q", p.Request, name)
		}
	}
	for _, k := range p.Kinds {
		for _, name := range k.Accepts {
			if _, ok := kinds[name]; !ok && name != host {
				return nil, fmt.Errorf("kind %q accepts unknown host or kind %q", k.Name, name)
			}
		}
	}
	return kinds, nil
}

// replay retains the latest generation even after retirement. Reversing the
// last update positions gives exactly the order of Lean's move-to-front book.
func (p discoveryPolicy) replay(kinds map[string]offerKind) ([]Offer, error) {
	book := make(map[string]Offer)
	last := make(map[string]int)
	for i, e := range p.Events {
		t := book[e.ID]
		valid := false
		switch e.Op {
		case "join":
			_, known := kinds[e.Kind]
			valid = known && t.Kind == "" && e.Generation > t.Generation
			t = Offer{ID: e.ID, Generation: e.Generation, Kind: e.Kind}
		case "leave", "retire":
			valid = t.Kind != "" && e.Kind == "" && e.Generation == t.Generation && t.Vacant == (e.Op == "retire")
			if e.Op == "leave" && kinds[t.Kind].Leave == "spare" {
				t.Vacant = true
			} else {
				t.Kind, t.Vacant = "", false
			}
		}
		if !valid || strings.TrimSpace(e.ID) == "" {
			return nil, fmt.Errorf("event %d: invalid or stale %q for %q generation %d", i+1, e.Op, e.ID, e.Generation)
		}
		book[e.ID], last[e.ID] = t, i
	}
	out := make([]Offer, 0, len(book))
	for i := len(p.Events) - 1; i >= 0; i-- {
		id := p.Events[i].ID
		if last[id] == i {
			out = append(out, book[id])
		}
	}
	return out, nil
}

// Follow the client displaced by each possible reassignment. An absent
// kind stays in the cut but cannot displace a client in this roster.
func (p discoveryPolicy) decide(host string, kinds map[string]offerKind, room []Offer, universal bool) PeerDecision {
	representative := make(map[string]int)
	for i, s := range room {
		if _, seen := representative[s.Kind]; !seen || s.Vacant {
			representative[s.Kind] = i
		}
	}
	parent := make(map[string]string)
	var cut []string
	visit := func(name, from string) {
		if _, seen := parent[name]; !seen {
			parent[name] = from
			cut = append(cut, name)
		}
	}
	for _, k := range p.Accepts {
		visit(k, "")
	}
	for at := 0; at < len(cut); at++ {
		name := cut[at]
		i, present := representative[name]
		if !present {
			continue
		}
		next := kinds[name].Accepts
		if room[i].Vacant || slices.Contains(next, host) {
			var path []int
			for name != "" {
				path = append(path, representative[name])
				name = parent[name]
			}
			slices.Reverse(path)
			if universal {
				// A counterexample only needs the offers along the path.
				small := make([]Offer, len(path))
				for j, pos := range path {
					small[j], path[j] = room[pos], j
				}
				room = small
			}
			return PeerDecision{Roster: room, Alternative: reassign(host, room, path)}
		}
		for _, k := range next {
			visit(k, name)
		}
	}
	if universal {
		room = nil
	}
	return PeerDecision{Forced: true, Protected: cut, Roster: room}
}

func reassign(host string, room []Offer, path []int) *Assignment {
	a := &Assignment{First: room[path[0]].Kind, Others: []string{}, Unused: []string{}}
	to := make(map[int]string, len(path))
	for j, i := range path {
		if j+1 < len(path) {
			to[i] = room[path[j+1]].Kind
		} else if room[i].Vacant {
			a.Unused = append(a.Unused, host)
		} else {
			to[i] = host
		}
	}
	for i, s := range room {
		switch {
		case s.Vacant:
			if i != path[len(path)-1] {
				a.Unused = append(a.Unused, s.Kind)
			}
		case to[i] != "":
			a.Others = append(a.Others, to[i])
		default:
			a.Others = append(a.Others, s.Kind)
		}
	}
	return a
}
