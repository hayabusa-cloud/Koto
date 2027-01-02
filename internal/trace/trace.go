// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package trace checks finite reported executions against source and loan contracts.
package trace

import (
	"bytes"
	"errors"
	"fmt"
	"iter"
	"math/big"
	"slices"
	"text/scanner"

	"code.hybscloud.com/koto/custody"
	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/refine"
)

type Key = custody.Request

type request struct {
	Key
	Loans []string `json:"loans"`
	Class string   `json:"class,omitempty"`
	Entry string   `json:"entry,omitempty"`
}

type event struct {
	site       pollSite // Checked instruction for a physical or proposed cutover poll.
	Kind       string   `json:"kind"`
	Token      *uint64  `json:"token,omitempty"`
	Generation *uint64  `json:"generation,omitempty"`
	More       *bool    `json:"more,omitempty"`
	Capture    *int     `json:"capture,omitempty"`
	replyFields
}

// replyFields is the host observation at an actual or proposed poll.
type replyFields struct {
	Progress *uint64 `json:"progress,omitempty"`
	Control  *string `json:"control,omitempty"`
	Error    *uint64 `json:"error,omitempty"`
	Value    *bool   `json:"value,omitempty"`
}

type observation struct {
	progress uint64
	control  string
	failure  uint64
	value    bool
}

func (f replyFields) check(bound bool) error {
	if f.Progress == nil || f.Control == nil {
		return fmt.Errorf("poll requires progress and control")
	}
	if !bound && f.Value != nil {
		return fmt.Errorf("value is only allowed for a bound Bool receive")
	}
	if bound && *f.Control == "ok" && f.Value == nil {
		return fmt.Errorf("successful bound Bool receive requires value")
	}
	switch *f.Control {
	case "ok", "wouldBlock", "errMore":
		if f.Error != nil {
			return fmt.Errorf("error is only allowed with fail")
		}
	case "fail":
		if f.Error == nil {
			return fmt.Errorf("fail requires error")
		}
	default:
		return fmt.Errorf("unknown control %q", *f.Control)
	}
	return nil
}

func (e event) observation() observation {
	r := observation{progress: *e.Progress, control: *e.Control}
	// Cutover ignores placeholders until commit. Ordinary recordings
	// retain them for exact JSON replay.
	if e.Value != nil && (r.control == "ok" || e.site.action == nil) {
		r.value = *e.Value
	}
	if e.Error != nil {
		r.failure = *e.Error
	}
	return r
}

func (r observation) lean(branch bool) string {
	control := "." + r.control
	if r.control == "fail" {
		control = fmt.Sprintf("(.fail %d)", r.failure)
	}
	result := fmt.Sprintf("⟨%d, %s⟩", r.progress, control)
	if branch {
		return fmt.Sprintf("⟨%s, %t⟩", result, r.value)
	}
	return result
}

type input struct {
	Requests         []request         `json:"requests"`
	Events           []event           `json:"events"`
	Permissions      []permissionEvent `json:"permissions,omitempty"`
	Captures         []captureBatch    `json:"captures,omitempty"`
	MaxNoncommitting *uint64           `json:"max_noncommitting,omitempty"`
	Cutover          []command         `json:"cutover,omitempty"`
}

// Budget reports a conditional polling bound. Bounds are decimal natural
// numbers; their products need not fit in the input limit's uint64 range.
type Budget struct {
	MaxNoncommitting      uint64 `json:"max_noncommitting"`
	RemainingCredit       uint64 `json:"remaining_credit"`
	AttemptBound          string `json:"attempt_bound"`
	RemainingAttemptBound string `json:"remaining_attempt_bound"`
}

// ReleaseRow identifies the first borrowed slots reachable on any remaining receive path.
type ReleaseRow struct {
	Key
	Slots []int `json:"slots"`
}

// Result describes an accepted finite prefix. Certificate still requires Lean checking.
type Result struct {
	Fragment        string           `json:"fragment,omitempty"`
	Events          int              `json:"events"`
	Polls           int              `json:"polls"`
	Noncommitting   int              `json:"noncommitting_polls"`
	Budget          *Budget          `json:"poll_budget,omitempty"`
	Position        int              `json:"position"`
	SourceDone      bool             `json:"source_done"`
	Returned        *lang.Value      `json:"returned,omitempty"`
	RequestsDrained bool             `json:"requests_drained"`
	Residual        lang.Residual    `json:"residual"`
	Live            []Key            `json:"live_requests"`
	ReleaseFrontier []ReleaseRow     `json:"release_frontier"`
	Cutover         *Cutover         `json:"cutover,omitempty"`
	Admission       *AdmissionReport `json:"admission,omitempty"`
	Captures        *CaptureReport   `json:"captures,omitempty"`
	Retired         []string         `json:"retired_resources"`
	Certificate     string           `json:"-"`
}

type ledger struct {
	issued, live, results, cancellations []Key
	retired                              []lang.Resource
	// Absence means never admitted. A final completion leaves a false
	// entry so the same token and generation cannot be admitted again.
	active map[Key]bool
}

// Preserve admission order without shifting the whole queue on every
// completion. Settled keys can be discarded at the next custody check.
func (s *ledger) pending() []Key {
	s.live = slices.DeleteFunc(s.live, func(q Key) bool { return !s.active[q] })
	return s.live
}

func (s *ledger) lastBorrower(loans map[Key][]lang.Resource, slot lang.Resource) (Key, bool) {
	for _, q := range slices.Backward(s.pending()) {
		if slices.Contains(loans[q], slot) {
			return q, true
		}
	}
	return Key{}, false
}

// Replay appends in event order. Reports and Lifetime.State put the newest
// entry first. Convert once, after the final event and before either reader.
func (s *ledger) finish() {
	slices.Reverse(s.issued)
	slices.Reverse(s.pending())
	slices.Reverse(s.results)
	slices.Reverse(s.cancellations)
	slices.Reverse(s.retired)
}

func (in *input) bindings(p lang.Program) (map[string]lang.Resource, map[Key][]lang.Resource, error) {
	resources := make(map[string]lang.Resource, len(p.Resources))
	for _, r := range p.Resources {
		resources[r.Name] = r
	}
	loans := make(map[Key][]lang.Resource, len(in.Requests))
	for i, q := range in.Requests {
		if !q.Key.Valid() || q.Loans == nil {
			return nil, nil, fmt.Errorf("request %d: require nonzero token and generation and a loans array", i+1)
		}
		if _, exists := loans[q.Key]; exists {
			return nil, nil, fmt.Errorf("request %d: duplicate key %v", i+1, q.Key)
		}
		loans[q.Key] = []lang.Resource{}
		for _, name := range q.Loans {
			r, exists := resources[name]
			if !exists {
				return nil, nil, fmt.Errorf("request %d: unknown resource %q", i+1, name)
			}
			if slices.Contains(loans[q.Key], r) {
				return nil, nil, fmt.Errorf("request %d: duplicate loan %q", i+1, name)
			}
			loans[q.Key] = append(loans[q.Key], r)
		}
	}
	return resources, loans, nil
}

// These errors identify invalid inputs supplied separately from the history.
// A well-formed proposal can still be refused by the replay.
var (
	ErrAdmissionBinding = errors.New("admission binding")
	ErrRetryPolicy      = errors.New("retry policy")
	ErrUpdateSpec       = errors.New("update specification")
	ErrEditSyntax       = errors.New("invalid edit")
)

// Options supplies evidence independently of the reported events.
// A nil document is absent. A supplied empty document must pass its parser.
type Options struct {
	Admission   []byte           // physical admission contract
	Issuers     []*refine.Issuer // current issuer followed by any replacement
	RetryPolicy []byte           // proposed policy at the final ticket
	Edit        []byte           // proposed source continuation at the recorded instruction
	EditPath    string           // diagnostic location, excluded from the certificate
}

// Check replays a finite endpoint and its JSON trace without executing host code.
func Check(endpoint lang.Endpoint, data []byte, options Options) (Result, error) {
	p := endpoint.Program
	cursor, out, err := newCursor(endpoint, options.Edit != nil)
	if err != nil {
		return Result{}, err
	}
	var in *input
	if err := jsoninput.Read(bytes.NewReader(data), &in); err != nil {
		return Result{}, fmt.Errorf("trace JSON: %w", err)
	}
	if in == nil || in.Requests == nil || in.Events == nil {
		return Result{}, fmt.Errorf("trace requires requests and events arrays")
	}
	resources, loans, err := in.bindings(p)
	if err != nil {
		return Result{}, err
	}
	captures, err := resolveCaptures(in)
	if err != nil {
		return Result{}, err
	}
	authority, err := newAdmission(options.Admission, in, resources, loans, options.Issuers)
	if err != nil {
		return Result{}, err
	}
	var state ledger
	polls, noncommitting := 0, 0
	var credit uint64
	if in.MaxNoncommitting != nil {
		credit = *in.MaxNoncommitting
	}
	encoded := make([]string, 0, len(in.Events))
	for i, e := range in.Events {
		if in.Cutover != nil && e.Kind == "poll" {
			e.site = cursor.offerAt(cursor.position)
			in.Events[i].site = e.site
		}
		if authority != nil {
			if err := authority.messages(i, in.Permissions); err != nil {
				return Result{}, err
			}
		}
		var released *lang.Resource
		if authority != nil && !cursor.done() && e.Kind == "poll" && e.Control != nil && *e.Control == "ok" {
			if a := cursor.action(); a.Kind == "release" {
				released = &p.Resources[a.Resource]
			}
		}
		label, err := cursor.step(loans, &state, e)
		if err != nil {
			if blocked, ok := err.(*blockedRelease); ok && p.Choice != nil {
				// Reconstruct the chosen arm only for a failed release.
				replies := make([]bool, 0, len(cursor.committed))
				for _, past := range in.Events[:i] {
					if past.Kind == "poll" && *past.Control == "ok" {
						replies = append(replies, past.Value != nil && *past.Value)
					}
				}
				blocked.at = p.PositionAfter(replies)
			}
			return Result{}, fmt.Errorf("event %d (%s): %w", i+1, e.Kind, err)
		}
		if authority != nil {
			if err := authority.physical(e, released); err != nil {
				return Result{}, fmt.Errorf("event %d: %w", i+1, err)
			}
		}
		if e.Kind == "poll" {
			polls++
			if *e.Control != "ok" {
				noncommitting++
			}
			if in.MaxNoncommitting != nil {
				if *e.Control == "ok" {
					credit = *in.MaxNoncommitting
				} else if credit == 0 {
					if cursor.tree != nil {
						return Result{}, fmt.Errorf("event %d (poll): graph position %d exceeds max_noncommitting %d", i+1, cursor.position, *in.MaxNoncommitting)
					}
					return Result{}, fmt.Errorf("event %d (poll): action %d exceeds max_noncommitting %d", i+1, cursor.position+1, *in.MaxNoncommitting)
				} else {
					credit--
				}
			}
		}
		encoded = append(encoded, label)
	}
	residual, err := p.ResidualAfter(cursor.committed)
	if err != nil {
		return Result{}, err
	}
	state.finish()
	result := Result{
		Events: len(in.Events), Position: cursor.position, SourceDone: cursor.done(), Captures: captures,
		Polls: polls, Noncommitting: noncommitting,
		RequestsDrained: len(state.live) == 0, Residual: residual,
		Live: append([]Key{}, state.live...), Retired: []string{},
		ReleaseFrontier: []ReleaseRow{},
	}
	if authority != nil {
		if err := authority.messages(len(in.Events), in.Permissions); err != nil {
			return Result{}, err
		}
		result.Admission = authority.report()
	}
	for _, key := range state.live {
		if slots := cursor.firstReleases(loans[key]); len(slots) != 0 {
			result.ReleaseFrontier = append(result.ReleaseFrontier, ReleaseRow{key, slots})
		}
	}
	if captures != nil && !cursor.done() && cursor.action().Kind == "release" {
		captures.NextRelease = captures.releaseDemand(p.Resources[cursor.action().Resource], state.live, loans)
	}
	if in.MaxNoncommitting != nil {
		limit := *in.MaxNoncommitting
		result.Budget = &Budget{
			MaxNoncommitting: limit, RemainingCredit: credit,
			AttemptBound:          pollPotential(limit, cursor.depth(), limit),
			RemainingAttemptBound: pollPotential(limit, cursor.remaining(), credit),
		}
	}
	for _, r := range state.retired {
		result.Retired = append(result.Retired, r.Name)
	}
	if in.Cutover != nil {
		result.Cutover, err = checkCutover(cursor, in, loans)
		if err != nil {
			return Result{}, err
		}
	}
	var policy *retryPolicy
	if options.RetryPolicy != nil {
		if result.Cutover == nil || result.Budget == nil {
			return Result{}, fmt.Errorf("-retry-policy requires cutover and max_noncommitting in the trace")
		}
		policy, err = readRetryPolicy(options.RetryPolicy)
		if err != nil {
			return Result{}, fmt.Errorf("%w: %w", ErrRetryPolicy, err)
		}
	}
	decision := policy != nil || options.Edit != nil
	if cursor.tree != nil {
		result.Fragment = "F_branch"
		if result.SourceDone {
			value := cursor.current.Value
			result.Returned = &value
		}
		result.Certificate = branchCertificate(endpoint, cursor, out, in.Requests, loans, encoded, state, result, decision)
	} else {
		result.Certificate = certificate(endpoint, out.Residual, in.Requests, loans, encoded, state, result)
	}
	if decision {
		check, err := decisionCertificate(endpoint, result, policy, options.Edit, options.EditPath)
		if err != nil {
			return Result{}, err
		}
		result.Certificate += check
	}
	return result, nil
}

func pollPotential(limit uint64, actions int, credit uint64) string {
	if actions == 0 {
		return "0"
	}
	var stride, result, tail big.Int
	stride.SetUint64(limit)
	stride.Add(&stride, big.NewInt(1))
	result.SetInt64(int64(actions - 1))
	result.Mul(&result, &stride)
	tail.SetUint64(credit)
	result.Add(&result, &tail)
	result.Add(&result, big.NewInt(1))
	return result.String()
}

func (cursor *sourceCursor) step(loans map[Key][]lang.Resource, state *ledger, e event) (string, error) {
	if e.Capture != nil {
		return "", fmt.Errorf("capture requires a cqe delivery from the captures array")
	}
	if e.Kind != "poll" {
		return state.recordHost(loans, e)
	}
	if e.Token != nil || e.Generation != nil || e.More != nil || e.Progress == nil || e.Control == nil {
		return "", fmt.Errorf("poll requires progress and control; request fields are forbidden")
	}
	site := cursor.offerAt(cursor.position)
	if site.action == nil {
		return "", fmt.Errorf("poll after source completion")
	}
	if err := e.replyFields.check(site.binds); err != nil {
		return "", err
	}
	reply := e.observation()
	if err := cursor.poll(loans, state, reply); err != nil {
		return "", err
	}
	return fmt.Sprintf("(.poll %s %s)", cursor.program.LeanAction(*site.action), reply.lean(cursor.code != nil)), nil
}

func (state *ledger) recordHost(loans map[Key][]lang.Resource, e event) (string, error) {
	if err := state.host(loans, e); err != nil {
		return "", err
	}
	extra := ""
	if e.More != nil {
		extra = fmt.Sprintf(" %t", *e.More)
	}
	q := Key{Token: *e.Token, Generation: *e.Generation}
	return fmt.Sprintf("(.host (.%s %s%s))", e.Kind, leanKey(q), extra), nil
}

func (state *ledger) host(loans map[Key][]lang.Resource, e event) error {
	if e.Kind != "admit" && e.Kind != "result" && e.Kind != "cancel" && e.Kind != "cqe" {
		return fmt.Errorf("unknown event kind %q", e.Kind)
	}
	if e.Token == nil || e.Generation == nil || e.Progress != nil || e.Control != nil || e.Error != nil || e.Value != nil {
		return fmt.Errorf("host event requires token and generation; poll fields are forbidden")
	}
	if (e.Kind == "cqe") != (e.More != nil) {
		return fmt.Errorf("more is required exactly for cqe")
	}
	q := Key{Token: *e.Token, Generation: *e.Generation}
	borrowed, declared := loans[q]
	if !declared {
		return fmt.Errorf("undeclared request %v", q)
	}
	if e.Kind == "admit" {
		if _, issued := state.active[q]; issued {
			return fmt.Errorf("request %v already issued", q)
		}
		for _, r := range borrowed {
			if slices.Contains(state.retired, r) {
				return fmt.Errorf("request %v borrows released resource %q", q, r.Name)
			}
		}
		if state.active == nil {
			state.active = make(map[Key]bool)
		}
		state.active[q] = true
		state.issued = append(state.issued, q)
		state.live = append(state.live, q)
	} else {
		if !state.active[q] {
			return fmt.Errorf("request %v is not live", q)
		}
		switch e.Kind {
		case "result":
			state.results = append(state.results, q)
		case "cancel":
			state.cancellations = append(state.cancellations, q)
		case "cqe":
			if !*e.More {
				state.active[q] = false
			}
		}
	}
	return nil
}

// Keep the ledger order and the full request identity across token reuse.
func borrowers(live []Key, loans map[Key][]lang.Resource, slot lang.Resource) iter.Seq[Key] {
	return func(yield func(Key) bool) {
		for _, q := range live {
			if slices.Contains(loans[q], slot) && !yield(q) {
				return
			}
		}
	}
}

type blockedRelease struct {
	name string
	at   scanner.Position
	key  Key
}

func (e *blockedRelease) Error() string {
	where := ""
	if e.at.IsValid() {
		where = " at " + e.at.String()
	}
	return fmt.Sprintf("release %q%s blocked by live request %v", e.name, where, e.key)
}

// poll applies a typed reply after the caller has matched the current offer.
func (cursor *sourceCursor) poll(loans map[Key][]lang.Resource, state *ledger, reply observation) error {
	if reply.control != "ok" {
		return nil
	}
	if a := cursor.action(); a.Kind == "release" {
		r := cursor.program.Resources[a.Resource]
		if q, ok := state.lastBorrower(loans, r); ok {
			return &blockedRelease{name: r.Name, at: a.Position, key: q}
		}
		state.retired = append(state.retired, r)
	}
	cursor.commit(reply.value)
	return nil
}
