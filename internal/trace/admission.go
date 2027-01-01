// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"fmt"
	"maps"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/refine"
)

type admissionRoute struct {
	Class string   `json:"class"`
	All   []string `json:"all"`
}

type admissionBinding struct {
	Resource string           `json:"resource"`
	Routes   []admissionRoute `json:"routes"`
	Add      []admissionRoute `json:"add,omitzero"` // nil for no replacement, [] for a replacement that never borrows
}

type permissionEvent struct {
	After *int   `json:"after"`
	Op    string `json:"op"`
	Site  string `json:"site,omitempty"`
	Key   *Key   `json:"key,omitempty"`
	Keys  []Key  `json:"keys,omitempty"`
}

type permissionGate struct {
	sealed      bool
	pins        map[Key]bool
	firstReport []Key // nil until delivery, empty when the site reports no grants
}

// Grants are a set. Only the first report's order selects the witness,
// even if a retransmission reorders or repeats keys.
func (g *permissionGate) acceptReport(keys []Key) bool {
	if !g.sealed {
		return false
	}
	reported := make(map[Key]bool, len(keys))
	for _, q := range keys {
		reported[q] = true
	}
	if !maps.Equal(g.pins, reported) {
		return false
	}
	if g.firstReport == nil {
		g.firstReport = keys
	}
	return true
}

type obstruction struct {
	admissionRoute
	// A nil key means this route still admits fresh identities.
	Key *Key `json:"key,omitempty"`
}

// AdmissionReport describes all routes that may use one resource incarnation.
// Obstacle is the first route still compatible with the collected receipts.
type AdmissionReport struct {
	Resource    string            `json:"resource"`
	Obstacle    *obstruction      `json:"obstacle"`
	GuardReused *bool             `json:"guard_reused,omitempty"`
	Derived     *admissionBinding `json:"derived,omitempty"`
	state       *admission
}

type admission struct {
	slot                      lang.Resource
	routes                    []admissionRoute
	guards                    []admissionRoute
	original                  int
	reuse                     *bool
	siteIDs, classIDs         map[string]int
	gates                     map[string]*permissionGate
	requests                  []request
	classes                   map[Key]string
	issued, disposed, learned map[Key]bool
	next, eventCount          int
	script                    []string
	issuer                    *physicalIssuer
}

func newAdmission(data []byte, in *input, resources map[string]lang.Resource, loans map[Key][]lang.Resource, sources []*refine.Issuer) (*admission, error) {
	if len(sources) == 0 && slices.ContainsFunc(in.Requests, func(q request) bool { return q.Entry != "" }) {
		return nil, fmt.Errorf("request entries require -issuer")
	}
	if data == nil && len(sources) == 0 {
		if in.Permissions != nil || slices.ContainsFunc(in.Requests, func(q request) bool { return q.Class != "" }) {
			return nil, fmt.Errorf("permissions and request classes require an independent -admission binding")
		}
		return nil, nil
	}
	var binding admissionBinding
	if data != nil {
		if err := jsoninput.ReadNonNull(bytes.NewReader(data), &binding); err != nil {
			return nil, fmt.Errorf("%w: %w", ErrAdmissionBinding, err)
		}
		if binding.Routes == nil {
			return nil, fmt.Errorf("%w requires a routes array", ErrAdmissionBinding)
		}
		for _, r := range append(slices.Clone(binding.Routes), binding.Add...) {
			if r.Class == "" || r.All == nil || slices.Contains(r.All, "") {
				return nil, fmt.Errorf("%w route requires a class and an all array of named sites", ErrAdmissionBinding)
			}
		}
	}
	var issuer *physicalIssuer
	if len(sources) != 0 {
		var err error
		issuer, err = bindIssuer(sources, in.Requests)
		if err != nil {
			return nil, err
		}
		if data != nil {
			if err := issuer.compare(binding); err != nil {
				return nil, fmt.Errorf("%w: %w", ErrAdmissionBinding, err)
			}
		}
		binding = issuer.binding
	}
	slot, exists := resources[binding.Resource]
	if !exists {
		return nil, fmt.Errorf("%w: unknown source resource %q", ErrAdmissionBinding, binding.Resource)
	}
	if binding.Routes == nil {
		return nil, fmt.Errorf("%w requires a routes array", ErrAdmissionBinding)
	}
	a := &admission{slot: slot, routes: append(slices.Clone(binding.Routes), binding.Add...), original: len(binding.Routes), requests: in.Requests, eventCount: len(in.Events), issuer: issuer,
		classIDs: map[string]int{}, siteIDs: map[string]int{}, gates: map[string]*permissionGate{},
		classes: map[Key]string{}, issued: map[Key]bool{}, disposed: map[Key]bool{}, learned: map[Key]bool{}}
	if issuer != nil {
		for _, src := range sources {
			for _, site := range src.Sites {
				a.addGate(site)
			}
			for _, e := range src.Entries {
				if _, ok := a.classIDs[e.Name]; !ok {
					a.classIDs[e.Name] = len(a.classIDs)
				}
			}
		}
	}
	for _, r := range a.routes {
		if _, ok := a.classIDs[r.Class]; !ok {
			a.classIDs[r.Class] = len(a.classIDs)
		}
		for _, site := range r.All {
			a.addGate(site)
		}
	}
	a.guards = a.routes
	if binding.Add != nil {
		reusable := reusesGuard(binding.Routes, binding.Add)
		a.reuse = &reusable
		if reusable {
			a.guards = binding.Routes
		}
	}
	for _, q := range in.Requests {
		_, hasClass := a.classIDs[q.Class]
		if q.Class != "" && !hasClass || hasClass != slices.Contains(loans[q.Key], slot) {
			return nil, fmt.Errorf("request %v must name a binding class exactly when it borrows %q", q.Key, slot.Name)
		}
		a.classes[q.Key] = q.Class
	}
	return a, nil
}

func (a *admission) addGate(site string) {
	if _, ok := a.siteIDs[site]; !ok {
		a.siteIDs[site] = len(a.siteIDs)
		a.gates[site] = &permissionGate{pins: make(map[Key]bool)}
	}
}

func (a *admission) record(op string) {
	a.script = append(a.script, op)
	if a.issuer != nil {
		a.issuer.actions = append(a.issuer.actions, "(.step "+op+")")
	}
}

func reusesGuard(old, added []admissionRoute) bool {
	if slices.ContainsFunc(old, func(r admissionRoute) bool { return len(r.All) == 0 }) {
		return true
	}
	for _, next := range added {
		covered := slices.ContainsFunc(old, func(r admissionRoute) bool { return r.Class == next.Class && subset(r.All, next.All) })
		if !covered {
			return false
		}
	}
	return true
}

func (a *admission) messages(gap int, events []permissionEvent) error {
	for a.next < len(events) {
		msg := events[a.next]
		if msg.After == nil || *msg.After < gap || *msg.After > a.eventCount {
			return fmt.Errorf("permission %d requires an ordered event count", a.next+1)
		}
		if *msg.After != gap {
			break
		}
		if msg.Op == "deliver" || msg.Op == "install" || msg.Op == "refused" {
			if err := a.atIssuer(msg); err != nil {
				return fmt.Errorf("permission %d (%s): %w", a.next+1, msg.Op, err)
			}
			a.next++
			continue
		}
		event, err := a.message(msg)
		if err != nil {
			return fmt.Errorf("permission %d (%s): %w", a.next+1, msg.Op, err)
		}
		a.record(event)
		a.next++
	}
	return nil
}

func (a *admission) message(m permissionEvent) (string, error) {
	hasSite := m.Op == "grant" || m.Op == "forget" || m.Op == "seal" || m.Op == "report"
	hasKey := m.Op == "grant" || m.Op == "forget" || m.Op == "withdraw" || m.Op == "learn"
	if hasSite != (m.Site != "") || hasKey != (m.Key != nil) || (m.Op == "report") != (m.Keys != nil) {
		return "", fmt.Errorf("invalid site, key or keys fields")
	}
	g := a.gates[m.Site]
	if hasSite && g == nil {
		return "", fmt.Errorf("unknown site %q", m.Site)
	}
	msg := "." + m.Op
	var q Key
	if hasKey {
		q = *m.Key
		if _, ok := a.classes[q]; !ok {
			return "", fmt.Errorf("unknown request %v", q)
		}
		msg = "(" + msg + " " + leanKey(q) + ")"
	}
	switch m.Op {
	case "grant":
		if g.sealed {
			return "", fmt.Errorf("site %q has sealed", m.Site)
		}
		g.pins[q] = true
	case "forget":
		if g.sealed || !a.disposed[q] {
			return "", fmt.Errorf("forget requires an open site and an irrevocable disposition for %v", q)
		}
		delete(g.pins, q)
	case "seal":
		g.sealed = true
	case "report":
		if !g.acceptReport(m.Keys) {
			return "", fmt.Errorf("report differs from the sealed grants at %q", m.Site)
		}
		msg = "(.report " + list(m.Keys, leanKey) + ")"
	case "withdraw":
		if a.issued[q] {
			return "", fmt.Errorf("withdrawal follows physical admission of %v", q)
		}
		a.disposed[q] = true
	case "learn":
		if !a.disposed[q] {
			return "", fmt.Errorf("no terminal or withdrawal for %v", q)
		}
		a.learned[q] = true
	default:
		return "", fmt.Errorf("unknown permission event %q", m.Op)
	}
	if hasSite {
		msg = fmt.Sprintf("(.site %d %s)", a.siteIDs[m.Site], msg)
	}
	return msg, nil
}

func subset[T comparable](xs, ys []T) bool {
	for _, q := range xs {
		if !slices.Contains(ys, q) {
			return false
		}
	}
	return true
}

func (a *admission) permits(r admissionRoute, q Key, reportedOnly bool) bool {
	for _, name := range r.All {
		g := a.gates[name]
		if (!reportedOnly || g.firstReport != nil) && !g.pins[q] {
			return false
		}
	}
	return true
}

func (a *admission) obstacle() *obstruction {
	for _, r := range a.guards {
		first := slices.IndexFunc(r.All, func(name string) bool { return a.gates[name].firstReport != nil })
		if first < 0 {
			return &obstruction{admissionRoute: r}
		}
		for _, q := range a.gates[r.All[first]].firstReport {
			if a.classes[q] == r.Class && !a.learned[q] && a.permits(r, q, true) {
				return &obstruction{r, &q}
			}
		}
	}
	return nil
}

func (a *admission) physical(e event, released *lang.Resource) error {
	if e.Kind == "poll" {
		if released == nil || *released != a.slot {
			return nil
		}
		if w := a.obstacle(); w != nil {
			if w.Key == nil {
				return fmt.Errorf("release %q: a fresh %q request can still use %v", a.slot.Name, w.Class, w.All)
			}
			return fmt.Errorf("release %q: %v can still use %q route %v", a.slot.Name, *w.Key, w.Class, w.All)
		}
		a.record("(.physical (.release " + lang.LeanResource(a.slot) + "))")
		return nil
	}
	q := Key{Token: *e.Token, Generation: *e.Generation}
	switch e.Kind {
	case "admit":
		if a.issuer != nil {
			if err := a.issuer.admit(q); err != nil {
				return err
			}
		}
		class := a.classes[q]
		if a.disposed[q] || class != "" && !slices.ContainsFunc(a.routes, func(r admissionRoute) bool { return r.Class == class && a.permits(r, q, false) }) {
			return fmt.Errorf("no usable admission route for %v", q)
		}
		a.issued[q] = true
	case "cqe":
		if !*e.More {
			a.disposed[q] = true
		}
	}
	extra := ""
	if e.More != nil {
		extra = fmt.Sprintf(" %t", *e.More)
	}
	a.record(fmt.Sprintf("(.physical (.%s %s%s))", e.Kind, leanKey(q), extra))
	return nil
}

func (a *admission) report() *AdmissionReport {
	r := &AdmissionReport{Resource: a.slot.Name, Obstacle: a.obstacle(), GuardReused: a.reuse, state: a}
	if a.issuer != nil {
		r.Derived = &a.issuer.binding
	}
	return r
}

func (a *admission) leanRoute(r admissionRoute) string {
	return fmt.Sprintf("⟨%d, %s⟩", a.classIDs[r.Class], list(r.All, func(s string) string { return fmt.Sprint(a.siteIDs[s]) }))
}

func writeAdmission(b *strings.Builder, r *AdmissionReport, machine string) {
	if r == nil {
		return
	}
	a := r.state
	fmt.Fprintf(b, "def protectedResource : Sequence.Resource := %s\n", lang.LeanResource(a.slot))
	if r.GuardReused == nil {
		fmt.Fprintf(b, "def admissionRoutes : List LoanAuthority.Route := %s\n", list(a.routes, a.leanRoute))
	} else {
		fmt.Fprintf(b, "def oldRoutes : List LoanAuthority.Route := %s\ndef addedRoutes : List LoanAuthority.Route := %s\n",
			list(a.routes[:a.original], a.leanRoute), list(a.routes[a.original:], a.leanRoute))
		b.WriteString("def admissionRoutes := oldRoutes ++ addedRoutes\n")
		fmt.Fprintf(b, "theorem edit_checked : LoanAuthority.reusable oldRoutes addedRoutes = %t := rfl\n#print axioms edit_checked\n", *r.GuardReused)
		if *r.GuardReused {
			b.WriteString("theorem same_guard (k : LoanAuthority.Kind) (v : LoanAuthority.View) : LoanAuthority.obstruction k v admissionRoutes = LoanAuthority.obstruction k v oldRoutes := LoanAuthority.reuse_guard edit_checked k v\n#print axioms same_guard\n")
		}
	}
	fmt.Fprint(b, "def requestKind (outside : LoanAuthority.Kind) : LoanAuthority.Kind := fun q => ")
	for _, req := range a.requests {
		label := "none"
		if req.Class != "" {
			label = fmt.Sprintf("some %d", a.classIDs[req.Class])
		}
		fmt.Fprintf(b, "if q = %s then %s else ", leanKey(req.Key), label)
	}
	b.WriteString("outside q\n")
	fmt.Fprintf(b, "def declaredRequests : List Lifetime.Key := %s\n", list(a.requests, func(req request) string { return leanKey(req.Key) }))
	fmt.Fprintf(b, "def protocol : List LoanAuthority.Op := [%s]\n", strings.Join(a.script, ", "))
	if a.issuer != nil {
		writeIssuer(b, a)
	}
	verdict := "none"
	if w := r.Obstacle; w != nil {
		which := ".fresh"
		if w.Key != nil {
			which = ".named " + leanKey(*w.Key)
		}
		verdict = fmt.Sprintf("some (%s, %s)", a.leanRoute(w.admissionRoute), which)
	}
	fmt.Fprintf(b, "def remaining : Option (LoanAuthority.Route × LoanAuthority.Obstacle) := %s\n", verdict)
	b.WriteString("theorem ground_loans (outside : LoanAuthority.Kind) : declaredRequests.all (fun q => (requestKind outside q).isSome == (loans q).contains protectedResource) = true := rfl\n")
	fmt.Fprintf(b, "theorem physical_word : protocol.flatMap LoanAuthority.Op.physicalEvents = (events.flatMap %s.Event.lifetimes).filter (LoanAuthority.keep protectedResource) := rfl\n", machine)
	b.WriteString(`theorem permissions_checked (outside : LoanAuthority.Kind) :
    LoanAuthority.evidence protectedResource (requestKind outside) admissionRoutes protocol = some remaining := rfl
theorem owner_verdict (outside : LoanAuthority.Kind) :
    LoanAuthority.obstruction (requestKind outside)
      ((protocol.flatMap LoanAuthority.Op.receipts).foldl LoanAuthority.View.hear ({} : LoanAuthority.Net).view)
      admissionRoutes = remaining := LoanAuthority.received_verdict (permissions_checked outside)
theorem physical_lifetime (outside : LoanAuthority.Kind) :
    ∃ s, LoanAuthority.Valid protectedResource (requestKind outside) admissionRoutes s ∧
      Lifetime.Run (LoanAuthority.focusLoans protectedResource (requestKind outside)) {}
        (protocol.flatMap LoanAuthority.Op.physicalEvents) s.ledger ∧
      LoanAuthority.obstruction (requestKind outside) s.view admissionRoutes = remaining := by
  obtain ⟨s,_,valid,ran,observed⟩ := LoanAuthority.evidence_sound (permissions_checked outside)
  exact ⟨s,valid,ran,observed⟩
#print axioms ground_loans
#print axioms physical_word
#print axioms permissions_checked
#print axioms owner_verdict
#print axioms physical_lifetime
`)
}
