// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"fmt"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
)

// A port event carries an ordinal on a committed send or receive. A move
// names the current worker and the physical owner retained by its successor.
type portEvent struct {
	Kind       string  `json:"kind"`
	Op         string  `json:"op"`
	Peer       string  `json:"peer"`
	Exchange   *int    `json:"exchange"`
	Ticket     *int    `json:"ticket"`
	Worker     *uint64 `json:"worker"`
	Owner      *uint64 `json:"owner"`
	Token      *uint64 `json:"token"`
	Generation *uint64 `json:"generation"`
	More       *bool   `json:"more"`
	Value      *uint32 `json:"value"`
	Progress   *uint64 `json:"progress"`
	Control    *string `json:"control"`
	Error      *uint64 `json:"error"`
}

// PortHistory is one participant's report. The linker supplies the common
// allowance and checks the addressing fields against the other participants.
type PortHistory struct {
	Requests []struct {
		Key
		Loans []string `json:"loans"`
	} `json:"requests"`
	Events []portEvent `json:"events"`
}

type PortResult struct {
	Worker        uint64          `json:"worker"`
	Position      int             `json:"position"`
	Data          []uint32        `json:"registers"`
	Held          []lang.Resource `json:"owned"`
	Live          []Key           `json:"live_requests"`
	Returned      *uint32         `json:"returned,omitempty"`
	Allowance     *uint64         `json:"attempt_bound,omitempty"`
	Balance       *uint64         `json:"remaining_bound,omitempty"`
	MinimumEvents uint64          `json:"minimum_events"`
	Polls         int             `json:"polls"`
	RetriesLeft   uint32          `json:"-"`
	// LoanLimit is the first blocked give-up or the return position.
	LoanLimit   int    `json:"-"`
	BlockedBy   []Key  `json:"-"`
	Certificate string `json:"-"`
}

// CheckPort binds the local replay to the bytes read by the caller. A .kir
// input and its embedded source describe the same events but are distinct files.
func CheckPort(p *lang.Protocol, input, data []byte) (PortResult, error) {
	return checkPort(p, input, data, nil)
}

func localHistory(p *lang.Protocol, input, data []byte) (PortResult, error) {
	var in struct {
		Limit *uint32 `json:"max_noncommitting"`
		PortHistory
	}
	var r PortResult
	if err := jsoninput.Read(bytes.NewReader(data), &in); err != nil {
		return r, err
	}
	r, err := in.replay(p, in.Limit, nil)
	if err != nil {
		return r, err
	}
	var b strings.Builder
	b.WriteString(r.Certificate)
	b.WriteString("def inputBytes : ByteArray := ")
	lang.WriteSourceBytes(&b, string(input))
	b.WriteString("\ndef historyBytes : ByteArray := ")
	lang.WriteSourceBytes(&b, string(data))
	r.Certificate = b.String()
	return r, nil
}

func (r PortResult) credit() string {
	if r.Allowance == nil {
		return "none"
	}
	return "(some credit)"
}

func checkPort(p *lang.Protocol, input, data, updates []byte) (PortResult, error) {
	r, err := localHistory(p, input, data)
	if err != nil {
		return r, err
	}
	var b strings.Builder
	b.WriteString(r.Certificate)
	fmt.Fprintf(&b, `
def requiredEvents : Nat := %d
theorem remainingEvents : Progress.work finalState = requiredEvents + 1 := by decide
#print axioms remainingEvents
theorem finishWithin (n : Nat) :
    (∃ more last, run loans finalState more = some last ∧ Progress.Returned last ∧ more.length ≤ n) ↔
      requiredEvents ≤ n := by
  rw [minimumEvents replay n, remainingEvents]
  exact Nat.succ_le_succ_iff
#print axioms finishWithin
`, r.MinimumEvents)
	check := "main"
	if updates != nil {
		check = "checkHistory"
	}
	fmt.Fprintf(&b, "\ndef %s := Cut.replayLocal inputBytes historyBytes endpoint %s loans events %s\n", check, p.LeanSlotNames(), r.credit())
	if updates != nil {
		if err := r.writeUpdates(&b, p, updates); err != nil {
			return PortResult{}, fmt.Errorf("%w: %w", ErrUpdateSpec, err)
		}
	}
	r.Certificate = b.String()
	return r, nil
}

// ReplayLinked produces a proof fragment inside the participant's namespace.
// For each locally valid poll, match checks the event against the instruction
// that was pending before the poll. A mismatch stops replay at that event.
func (in PortHistory) ReplayLinked(p *lang.Protocol, limit uint32, match func(event, position int) error) (PortResult, error) {
	return in.replay(p, &limit, match)
}

func (in PortHistory) replay(p *lang.Protocol, limit *uint32, match func(event, position int) error) (PortResult, error) {
	linked := match != nil
	var r PortResult
	if in.Events == nil {
		return r, fmt.Errorf("expected one protocol history with events")
	}
	slots := map[string]lang.Resource{}
	for i, s := range p.Slots() {
		res := lang.Resource{ID: i, Kind: s.Kind, Name: s.Name}
		slots[s.Name] = res
		if i < len(p.Inputs) {
			r.Held = append(r.Held, res)
		}
	}
	loans := make(map[Key][]lang.Resource)
	var b strings.Builder
	if !linked {
		b.WriteString(p.Certificate())
	}
	name := "q"
	if len(in.Requests) == 0 {
		name = "_"
	}
	fmt.Fprintf(&b, "open Koto\ndef loans : Lifetime.Loans := fun %s => ", name)
	for i, q := range in.Requests {
		if !q.Key.Valid() {
			return r, fmt.Errorf("request %d: require nonzero token and generation", i+1)
		}
		if _, exists := loans[q.Key]; exists || len(q.Loans) == 0 {
			return r, fmt.Errorf("duplicate or empty loan for %v", q.Key)
		}
		for _, name := range q.Loans {
			slot, ok := slots[name]
			if !ok || slices.Contains(loans[q.Key], slot) {
				return r, fmt.Errorf("unknown or repeated loan %q", name)
			}
			loans[q.Key] = append(loans[q.Key], slot)
		}
		fmt.Fprintf(&b, "if q = %s then %s else ", leanKey(q.Key), list(loans[q.Key], lang.LeanResource))
	}
	b.WriteString("[]\n")
	var l ledger
	var history []string
	var waiting uint64
	for i, e := range in.Events {
		position := r.Position
		if linked && e.Kind == "poll" {
			if a := p.Code[position]; e.Op != a.Op {
				return PortResult{}, fmt.Errorf("%s: event %d: expected poll of %s", a.Position, i, a.Op)
			}
		} else if e.Op != "" || e.Peer != "" || e.Exchange != nil || e.Ticket != nil {
			return PortResult{}, fmt.Errorf("event %d: op, peer, exchange and ticket require a linked poll", i)
		}
		line, err := r.advancePort(p, slots, loans, &l, e)
		if err != nil {
			if e.Kind == "poll" {
				return PortResult{}, fmt.Errorf("%s: event %d: %w", p.Code[position].Position, i, err)
			}
			return PortResult{}, fmt.Errorf("event %d: %w", i, err)
		}
		if e.Kind == "poll" && limit != nil {
			if *e.Control == "ok" {
				waiting = 0
			} else {
				waiting++
				if waiting > uint64(*limit) {
					return PortResult{}, fmt.Errorf("%s: event %d: noncommitting allowance exceeded at position %d", p.Code[position].Position, i, position)
				}
			}
			if linked {
				if err := match(i, position); err != nil {
					return PortResult{}, err
				}
			}
		}
		history = append(history, line)
	}
	l.finish()
	// A long trace can leave only one key live. Do not retain the whole
	// admission buffer through the returned report.
	r.Live = slices.Clone(l.live)
	if a := p.Code[r.Position]; a.Op == "return" {
		x := a.Value.Eval(r.Data)
		r.Returned = &x
	}
	// Return needs no poll. Each live request needs one terminal completion.
	count := len(p.Code) - 1
	left := count - r.Position
	r.MinimumEvents = uint64(left) + uint64(len(r.Live))

	// Slots are fresh for the whole program. Without another owner event,
	// a live request still borrows the same slots at every later call.
	r.LoanLimit = count
	if len(l.live) != 0 {
		for i, a := range p.Code[r.Position:] {
			if a.Op != "delegate" && a.Op != "release" {
				continue
			}
			if keys := slices.Collect(borrowers(l.live, loans, slots[a.Slot.Name])); len(keys) != 0 {
				r.LoanLimit, r.BlockedBy = r.Position+i, keys
				break
			}
		}
	}
	fmt.Fprintf(&b, "def events : List Event := [%s]\n", strings.Join(history, ","))
	fmt.Fprintf(&b, "def finalState : Cursor := { rest := endpoint.code.drop %d, worker := %d, held := %s, data := %s, ", r.Position, r.Worker, list(r.Held, lang.LeanResource), list(r.Data, func(x uint32) string { return fmt.Sprint(x) }))
	fmt.Fprintf(&b, "  ledger := {issued := %s, live := %s, results := %s, cancellations := %s, retired := %s} }\n", list(l.issued, leanKey), list(l.live, leanKey), list(l.results, leanKey), list(l.cancellations, leanKey), list(l.retired, lang.LeanResource))
	b.WriteString("theorem replay : run loans (start endpoint) events = some finalState := by decide\n#print axioms replay\n")
	b.WriteString("theorem resumed (xs : List Event) : run loans (start endpoint) (events ++ .move finalState.worker 0 :: xs) = run loans {finalState with worker := finalState.worker + 1} xs := resume replay xs\n#print axioms resumed\n")
	if limit != nil {
		limit := uint64(*limit)
		total, balance := uint64(count)*(limit+1), uint64(left)*(limit+1)-waiting
		r.Allowance, r.Balance = &total, &balance
		fmt.Fprintf(&b, "def credit := List.replicate %d %d\n", count, limit)
		if left > 0 {
			r.RetriesLeft = uint32(limit - waiting)
			fmt.Fprintf(&b, "def balance := %d :: List.replicate %d %d\n", r.RetriesLeft, left-1, limit)
		} else {
			b.WriteString("def balance : List Nat := []\n")
		}
		b.WriteString("theorem paid : meter credit ((attempts events).map Prod.fst) = some balance := by decide\n#print axioms paid\n")
		fmt.Fprintf(&b, "theorem cost : (attempts events).length = %d ∧ charge credit = %d ∧ charge balance = %d := by decide\n#print axioms cost\n", r.Polls, total, balance)
		if linked {
			b.WriteString("def observed : Service := ⟨loans, start endpoint, finalState, events, credit, balance, by decide, replay, paid⟩\n")
		}
	}
	if r.Returned != nil {
		fmt.Fprintf(&b, "theorem result : finalState.rest = [%s] ∧ (match finalState.rest with | [.ret n e] => e.eval finalState.data == %d && %d < n | _ => false) = true := by decide\n#print axioms result\n", p.LeanOp(p.Code[r.Position]), *r.Returned, *r.Returned)
	}
	r.Certificate = b.String()
	return r, nil
}

func (r *PortResult) advancePort(p *lang.Protocol, slots map[string]lang.Resource, loans map[Key][]lang.Resource, l *ledger, e portEvent) (string, error) {
	if e.Kind != "poll" && e.Kind != "move" {
		if e.Worker != nil || e.Owner != nil || e.Value != nil || e.Control != nil || e.Progress != nil || e.Error != nil {
			return "", fmt.Errorf("request event has worker or poll fields")
		}
		if e.Kind == "admit" && e.Token != nil && e.Generation != nil {
			for _, s := range loans[Key{Token: *e.Token, Generation: *e.Generation}] {
				if !slices.Contains(r.Held, s) {
					return "", fmt.Errorf("request borrows unowned %s", s.Name)
				}
			}
		}
		return l.recordHost(loans, event{Kind: e.Kind, Token: e.Token, Generation: e.Generation, More: e.More})
	}
	if e.Worker == nil || *e.Worker != r.Worker || e.Token != nil || e.Generation != nil || e.More != nil {
		return "", fmt.Errorf("missing or stale worker, or misplaced request fields")
	}
	if e.Kind == "move" {
		if e.Owner == nil || *e.Owner != 0 || e.Control != nil || e.Progress != nil || e.Error != nil || e.Value != nil {
			return "", fmt.Errorf("move must retain the original I/O owner")
		}
		r.Worker++
		return fmt.Sprintf("(.move %d 0)", *e.Worker), nil
	}
	if e.Owner != nil || r.Position == len(p.Code)-1 {
		return "", fmt.Errorf("unexpected poll at position %d", r.Position)
	}
	if err := (replyFields{Control: e.Control, Progress: e.Progress, Error: e.Error}).check(false); err != nil {
		return "", err
	}
	a := p.Code[r.Position]
	commit := *e.Control == "ok"
	value := "none"
	if commit && (a.Op == "send" || a.Op == "recv") {
		if e.Value == nil {
			return "", fmt.Errorf("%s %s: missing rank", a.Op, a.Type)
		}
		if *e.Value >= a.Size {
			return "", fmt.Errorf("%s %s: rank %d outside [0, %d)", a.Op, a.Type, *e.Value, a.Size)
		}
		if a.Op == "send" {
			if want := a.Value.Eval(r.Data); *e.Value != want {
				return "", fmt.Errorf("send %s: %w", a.Type, p.RankMismatch(a.Type, want, *e.Value, ""))
			}
		}
		value = fmt.Sprintf("(some %d)", *e.Value)
	} else if e.Value != nil {
		return "", fmt.Errorf("%s: %s cannot carry a rank", a.Op, *e.Control)
	}
	r.Polls++
	if commit {
		s := slots[a.Slot.Name]
		switch a.Op {
		case "recv":
			r.Data = append(r.Data, *e.Value)
		case "acquire", "accept":
			r.Held = append([]lang.Resource{s}, r.Held...)
		case "delegate", "release":
			if q, ok := l.lastBorrower(loans, s); ok {
				return "", fmt.Errorf("%s: %s still borrowed by %s", a.Op, s.Name, q)
			}
			idx := slices.Index(r.Held, s)
			if idx < 0 {
				return "", fmt.Errorf("unowned %s", s.Name)
			}
			r.Held = slices.Delete(r.Held, idx, idx+1)
			l.retired = append(l.retired, s)
		}
		r.Position++
	}
	return fmt.Sprintf("(.poll %d %t %s)", r.Worker, commit, value), nil
}
