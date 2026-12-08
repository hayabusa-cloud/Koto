// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/refine"
)

type physicalIssuer struct {
	sources  []*refine.Issuer
	versions []map[string]refine.IssuerEntry
	binding  admissionBinding
	claimed  *admissionBinding
	entry    map[Key]string
	borrows  map[string]bool
	inbox    map[Key]map[string]bool
	active   int
	actions  []string
}

func bindIssuer(sources []*refine.Issuer, requests []request) (*physicalIssuer, error) {
	if len(sources) == 0 || len(sources) > 2 {
		return nil, fmt.Errorf("supply the original issuer and at most one replacement")
	}
	s := &physicalIssuer{sources: sources, borrows: map[string]bool{}, entry: map[Key]string{}, inbox: map[Key]map[string]bool{}}
	s.binding.Resource = sources[0].Resource
	separate := map[string]bool{}
	for version, src := range sources {
		if src.Resource != s.binding.Resource {
			return nil, fmt.Errorf("the replacement protects a different resource")
		}
		entries := map[string]refine.IssuerEntry{}
		routes := []admissionRoute{}
		for _, e := range src.Entries {
			separate[e.Name] = separate[e.Name] || e.Separate
			s.borrows[e.Name] = s.borrows[e.Name] || len(e.Routes) != 0
			if separate[e.Name] && s.borrows[e.Name] {
				return nil, fmt.Errorf("replacement changes the immutable successful footprint of entry %s", e.Name)
			}
			entries[e.Name] = e
			for _, sites := range e.Routes {
				routes = append(routes, admissionRoute{e.Name, sites})
			}
		}
		s.versions = append(s.versions, entries)
		if version == 0 {
			s.binding.Routes = routes
		} else {
			s.binding.Add = routes
		}
	}
	for i, q := range requests {
		borrows, ok := s.borrows[q.Entry]
		if !ok {
			return nil, fmt.Errorf("request %v requires an authentic issuer entry, got %q", q.Key, q.Entry)
		}
		want := ""
		if borrows {
			want = q.Entry
		}
		if q.Class != "" && q.Class != want {
			return nil, fmt.Errorf("request %v class disagrees with Go entry %s", q.Key, q.Entry)
		}
		requests[i].Class = want
		s.entry[q.Key] = q.Entry
	}
	return s, nil
}

func (s *physicalIssuer) compare(claim admissionBinding) error {
	if claim.Resource != s.binding.Resource || (claim.Add == nil) != (s.binding.Add == nil) {
		return fmt.Errorf("declared binding and Go source must protect the same resource and installation")
	}
	covers := func(routes, required []admissionRoute, subject string) error {
		for _, r := range required {
			if !slices.ContainsFunc(routes, func(q admissionRoute) bool { return q.Class == r.Class && subset(q.All, r.All) }) {
				return fmt.Errorf("%s misses a borrowing path for %s with only %q issued", subject, r.Class, r.All)
			}
		}
		return nil
	}
	for _, pair := range [][2][]admissionRoute{{claim.Routes, s.binding.Routes}, {claim.Add, s.binding.Add}} {
		if err := covers(pair[0], pair[1], "declared binding"); err != nil {
			return err
		}
		if err := covers(pair[1], pair[0], "Go issuer"); err != nil {
			return err
		}
	}
	s.claimed = &claim
	return nil
}

func (a *admission) atIssuer(m permissionEvent) error {
	s := a.issuer
	if s == nil {
		return fmt.Errorf("requires a checked Go issuer")
	}
	if m.Op == "refused" {
		if m.Key == nil || m.Site != "" || m.Keys != nil {
			return fmt.Errorf("refused requires one request key")
		}
		if err := s.outcome(*m.Key, "refuse"); err != nil {
			return err
		}
		s.actions = append(s.actions, "(.refused "+leanKey(*m.Key)+")")
		return nil
	}
	if m.Op == "install" {
		if m.Site != "" || m.Key != nil || m.Keys != nil || len(s.sources) != 2 || s.active != 0 {
			return fmt.Errorf("install requires one pending replacement and no operands")
		}
		s.active = 1
		s.actions = append(s.actions, ".install")
		return nil
	}
	g := a.gates[m.Site]
	if m.Key == nil || m.Keys != nil || g == nil || !slices.Contains(g.pins, *m.Key) {
		return fmt.Errorf("delivery requires a grant issued by the named site for this key")
	}
	q := *m.Key
	if s.inbox[q] == nil {
		s.inbox[q] = map[string]bool{}
	}
	s.inbox[q][m.Site] = true
	s.actions = append(s.actions, fmt.Sprintf("(.deliver %d %s)", a.siteIDs[m.Site], leanKey(q)))
	return nil
}

func (s *physicalIssuer) admit(q Key) error {
	want := "separate"
	if s.borrows[s.entry[q]] {
		want = "borrow"
	}
	return s.outcome(q, want)
}

func (s *physicalIssuer) outcome(q Key, want string) error {
	name := s.entry[q]
	e, ok := s.versions[s.active][name]
	if !ok {
		return fmt.Errorf("entry %q is absent from the active issuer", name)
	}
	if got := e.Eval(func(site string) bool { return s.inbox[q][site] }); got != want {
		return fmt.Errorf("entry %s returns %s on the delivered permissions for %v; reported operation requires %s", name, got, q, want)
	}
	return nil
}

func writeIssuer(b *strings.Builder, a *admission) {
	s := a.issuer
	n := 0
	fmt.Fprint(b, "def issuerEntryId (_q : Lifetime.Key) : Option Nat := ")
	for _, q := range a.requests {
		fmt.Fprintf(b, "if _q = %s then some %d else ", leanKey(q.Key), a.classIDs[q.Entry])
	}
	b.WriteString("none\n")
	for v, src := range s.sources {
		fmt.Fprintf(b, "-- Go issuer SHA-256: %x\n", src.Digest)
		var entries []string
		for _, e := range src.Entries {
			e.WriteCode(b, n, a.siteIDs)
			fmt.Fprintf(b, "theorem issuer%d_footprint : issuer%d.footprint = some %t := rfl\n", n, n, len(e.Routes) != 0)
			entries = append(entries, fmt.Sprintf("(%d, issuer%d)", a.classIDs[e.Name], n))
			n++
		}
		fmt.Fprintf(b, "def issuerVersion%d : List (Nat × Issuer.Code) := [%s]\n", v, strings.Join(entries, ", "))
		fmt.Fprintf(b, "def dispatch%d (q : Lifetime.Key) := (issuerEntryId q).bind fun i => issuerVersion%d.lookup i\n", v, v)
		rs := "admissionRoutes"
		if len(s.sources) == 2 {
			rs = []string{"oldRoutes", "addedRoutes"}[v]
		}
		fmt.Fprintf(b, "theorem inventory%d : Issuer.inventory issuerVersion%d = %s := rfl\n", v, v, rs)
		fmt.Fprintf(b, `theorem issuer%d_exact (k : LoanAuthority.Kind) (q : Lifetime.Key) (t : Nat) (h : k q = some t) (g : Nat → LoanAuthority.Gate) :
    LoanAuthority.eligible %s k g q = true ↔ ∃ c, (t,c) ∈ issuerVersion%d ∧ Issuer.May c .borrow (fun i => decide (q ∈ (g i).pins)) := by
  rw [← inventory%d]
  exact Issuer.inventory_exact _ h g
#print axioms issuer%d_exact
`, v, rs, v, v, v)
	}
	replacement := "none"
	if len(s.sources) == 2 {
		replacement = "(some dispatch1)"
	}
	fmt.Fprintf(b, "def issuerSources : Issuer.Sources := ⟨dispatch0,%s⟩\n", replacement)
	fmt.Fprintf(b, "def hostActions : List Issuer.Action := [%s]\n", strings.Join(s.actions, ", "))
	b.WriteString(`theorem issuer_protocol : hostActions.flatMap Issuer.Action.protocol = protocol := rfl
theorem issuer_run (outside : LoanAuthority.Kind) :
    (Issuer.execute protectedResource (requestKind outside) admissionRoutes issuerSources {} hostActions).isSome = true := rfl
theorem issuer_lifetime (outside : LoanAuthority.Kind) : ∃ h,
    Issuer.execute protectedResource (requestKind outside) admissionRoutes issuerSources {} hostActions = some h ∧
    Lifetime.Run (LoanAuthority.focusLoans protectedResource (requestKind outside)) {} (protocol.flatMap LoanAuthority.Op.physicalEvents) h.net.ledger := by
  obtain ⟨h,ran⟩ := Option.isSome_iff_exists.mp (issuer_run outside)
  exact ⟨h,ran,issuer_protocol ▸ Issuer.physical_run ran⟩
#print axioms issuer_run
#print axioms issuer_lifetime
`)
	if s.claimed != nil {
		writeCoverage(b, a)
	}
}

// Declared routes can contain redundant alternatives and additional sites.
// Allocate fresh indices for those names only in the comparison certificate.
func writeCoverage(b *strings.Builder, a *admission) {
	s := a.issuer
	sites := map[string]int{}
	for n, id := range a.siteIDs {
		sites[n] = id
	}
	for v, rs := range [][]admissionRoute{s.claimed.Routes, s.claimed.Add} {
		if v == 1 && len(s.sources) == 1 {
			break
		}
		decl := list(rs, func(r admissionRoute) string {
			return fmt.Sprintf("⟨%d,%s⟩", a.classIDs[r.Class], list(r.All, func(n string) string {
				id, ok := sites[n]
				if !ok {
					id = len(sites)
					sites[n] = id
				}
				return strconv.Itoa(id)
			}))
		})
		fmt.Fprintf(b, "def claim%d : List LoanAuthority.Route := %s\n", v, decl)
		fmt.Fprintf(b, "theorem claim%d_exact : Issuer.covers claim%d (Issuer.inventory issuerVersion%d) && Issuer.covers (Issuer.inventory issuerVersion%d) claim%d = true := rfl\n", v, v, v, v, v)
	}
}
