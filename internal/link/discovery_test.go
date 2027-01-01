// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"slices"
	"testing"
)

// Enumerate injections on individual provider positions, including equal
// kinds. This search has no cut, representatives or displacement paths.
func alternateExists(p discoveryPolicy, kinds map[string]offerKind, room []Offer) bool {
	providers := []string{"home"}
	requests := [][]string{p.Accepts} // Exclude the distinguished host.
	for _, s := range room {
		providers = append(providers, s.Kind)
		if !s.Vacant {
			requests = append(requests, append([]string{s.Kind}, kinds[s.Kind].Accepts...))
		}
	}
	var place func(int, uint) bool
	place = func(i int, used uint) bool {
		if i == len(requests) {
			return true
		}
		for j, k := range providers {
			if used&(1<<j) == 0 && slices.Contains(requests[i], k) && place(i+1, used|(1<<j)) {
				return true
			}
		}
		return false
	}
	return place(0, 0)
}

func TestDiscoveryAgainstInjections(t *testing.T) {
	var checks int
	for mask := range 256 {
		p := discoveryPolicy{Request: "root"}
		for i, name := range []string{"a", "b"} {
			if mask&(1<<i) != 0 {
				p.Accepts = append(p.Accepts, name)
			}
			k := offerKind{Name: name, Leave: "retire"}
			if mask&(4<<i) != 0 {
				k.Leave = "spare"
			}
			if mask&(16<<i) != 0 {
				k.Accepts = append(k.Accepts, []string{"b", "a"}[i])
			}
			if mask&(64<<i) != 0 {
				k.Accepts = append(k.Accepts, "home")
			}
			p.Kinds = append(p.Kinds, k)
		}
		kinds, err := p.index("home")
		if err != nil {
			t.Fatal(err)
		}
		var choices, menu []Offer
		for _, k := range p.Kinds {
			choices = append(choices, Offer{Kind: k.Name})
			s := Offer{Kind: k.Name, Vacant: k.Leave == "spare"}
			menu = append(menu, s)
			if s.Vacant {
				choices = append(choices, s)
			}
		}
		stable := true
		var enumerate func([]Offer)
		enumerate = func(room []Offer) {
			alt := alternateExists(p, kinds, room)
			stable = stable && !alt
			d := p.decide("home", kinds, room, false)
			if d.Forced == alt || (d.Alternative != nil) != alt {
				t.Fatalf("menu %d, roster %+v, alternative %t, got %+v", mask, room, alt, d)
			}
			checks++
			if len(room) < 4 {
				for _, s := range choices {
					enumerate(append(room, s))
				}
			}
		}
		enumerate(nil)
		d := p.decide("home", kinds, menu, true)
		if d.Forced != stable || (!stable && !alternateExists(p, kinds, d.Roster)) {
			t.Fatalf("menu %d, stable %t, got %+v", mask, stable, d)
		}
	}
	t.Logf("%d concrete rosters under 256 admission policies", checks)
}

func TestDiscoverySharedBoundary(t *testing.T) {
	p := discoveryPolicy{Request: "Pip", Accepts: []string{"Lantern"}, Kinds: []offerKind{
		{"Lantern", []string{"Music"}, "retire"},
		{"Music", []string{"Grove"}, "retire"},
	}}
	kinds, err := p.index("Grove")
	if err != nil {
		t.Fatal(err)
	}
	joined := []Offer{{Kind: "Lantern"}, {Kind: "Music"}}
	left := p.decide("Grove", kinds, joined[:1], false)
	right := p.decide("Grove", kinds, joined[1:], false)
	together := p.decide("Grove", kinds, joined, false)
	if !left.Forced || !right.Forced || together.Forced || together.Alternative == nil ||
		together.Alternative.First != "Lantern" || !slices.Equal(together.Alternative.Others, []string{"Music", "Grove"}) {
		t.Fatalf("left %+v, right %+v, together %+v", left, right, together)
	}
}

func TestDiscoveryRejectsUnknownOffers(t *testing.T) {
	for _, p := range []discoveryPolicy{
		{Accepts: []string{"home"}},
		{Kinds: []offerKind{{Name: "a"}}},
		{Kinds: []offerKind{{Name: "a", Leave: "spare", Accepts: []string{"missing"}}}},
		{Kinds: []offerKind{{Name: "home", Leave: "spare"}}},
		{Kinds: []offerKind{{Name: "a", Leave: "spare"}, {Name: "a", Leave: "retire"}}},
	} {
		if _, err := p.index("home"); err == nil {
			t.Fatalf("accepted invalid policy %+v", p)
		}
	}
}

func TestDiscoveryRetirement(t *testing.T) {
	p := discoveryPolicy{Kinds: []offerKind{{Name: "guide", Leave: "spare"}}}
	kinds, err := p.index("home")
	if err != nil {
		t.Fatal(err)
	}
	p.Events = []discoveryEvent{
		{"join", "Bo", 1, "guide"},
		{"leave", "Bo", 1, ""},
		{"retire", "Bo", 1, ""},
		{"join", "Bo", 2, "guide"},
	}
	for _, bad := range []struct {
		after int
		event discoveryEvent
	}{
		{0, discoveryEvent{"join", "Bo", 0, "guide"}},
		{0, discoveryEvent{"join", "Bo", 1, "unknown"}},
		{1, p.Events[2]}, {1, p.Events[3]},
		{2, p.Events[1]}, {2, p.Events[3]},
		{3, p.Events[0]}, {3, p.Events[2]},
		{4, p.Events[1]}, {4, p.Events[2]},
	} {
		broken := p
		broken.Events = append(slices.Clone(p.Events[:bad.after]), bad.event)
		if _, err := broken.replay(kinds); err == nil {
			t.Fatalf("accepted %v", broken.Events)
		}
	}
	book, err := p.replay(kinds)
	if err != nil || !slices.Equal(book, []Offer{{"Bo", 2, "guide", false}}) {
		t.Fatalf("reused name: %+v, %v", book, err)
	}

	p.Events = append(p.Events,
		discoveryEvent{"join", "Jo", 1, "guide"},
		discoveryEvent{"join", "Mo", 1, "guide"},
		discoveryEvent{"leave", "Jo", 1, ""},
		discoveryEvent{"leave", "Bo", 2, ""},
		discoveryEvent{"retire", "Jo", 1, ""},
	)
	book, err = p.replay(kinds)
	want := []Offer{{"Jo", 1, "", false}, {"Bo", 2, "guide", true}, {"Mo", 1, "guide", false}}
	if err != nil || !slices.Equal(book, want) {
		t.Fatalf("latest update first: got %+v, %v, want %+v", book, err, want)
	}
}
