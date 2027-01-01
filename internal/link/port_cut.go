// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"encoding/json"
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

type portLog struct {
	Name   string `json:"name"`
	Source string `json:"source_sha256"`
	trace.PortHistory
}

// PortCut records the observed prefix separately from the complete plan.
type PortCut struct {
	Digest        string                      `json:"calls_sha256"`
	Roles         map[string]trace.PortResult `json:"roles"`
	Held          []Holding                   `json:"held"`
	InFlight      []Delivery                  `json:"in_flight"`
	Next          []NextCommit                `json:"next"`
	Rounds        [][]string                  `json:"rounds"`
	LoanLimits    []LoanLimit                 `json:"loan_limits"`
	Polls         int                         `json:"polls"`
	Remaining     uint64                      `json:"remaining_bound"`
	MinimumEvents uint64                      `json:"minimum_events"`
	Complete      bool                        `json:"complete"`
	HasTransport  bool                        `json:"-"`
	Transport     json.RawMessage             `json:"transport,omitempty"`
}

type Holding struct {
	Ticket int    `json:"ticket"`
	Role   string `json:"role"`
	Slot   string `json:"slot"`
	// The first round that can release or delegate this slot, counting
	// from one. Zero means no such call can run under the current loans.
	RelinquishRound int `json:"relinquish_round,omitempty"`
}

// Delivery carries a message or a delegated ticket. A borrowed slot used to
// send a message stays at the sender, even when that message is in flight.
type Delivery struct {
	Exchange int     `json:"exchange"`
	From     string  `json:"from"`
	Producer int     `json:"producer"`
	To       string  `json:"to"`
	Consumer int     `json:"consumer"`
	Rank     *uint32 `json:"rank,omitempty"`
	Ticket   int     `json:"ticket,omitempty"`
}

// Occurrence counts committed host calls, excluding retries and moves.
type Occurrence struct {
	Role     string `json:"role"`
	Position int    `json:"position"`
}

// LoanLimit records a local obstruction, even if a peer blocks earlier.
type LoanLimit struct {
	Occurrence
	BlockedBy []trace.Key `json:"blocked_by"`
}

// NextCommit describes the next prescribed success. A zero retry balance
// rules out another stall, but still permits the success itself.
type NextCommit struct {
	Occurrence
	Op string `json:"op"`
	PortAddress
	Rank        *uint32      `json:"rank,omitempty"`
	Ticket      int          `json:"ticket,omitempty"`
	RetriesLeft uint32       `json:"retries_left"`
	WaitingFor  []Occurrence `json:"waiting_for,omitempty"`
	BlockedBy   []trace.Key  `json:"blocked_by,omitempty"`
	CanCommit   bool         `json:"can_commit"`
}

func checkPortCut(b *strings.Builder, path string, roles []portRole, ids map[string]int, report PortReport) (*PortCut, error) {
	words := make([][]PortStep, len(roles))
	for i, role := range roles {
		words[i] = make([]PortStep, len(role.Code))
	}
	for _, s := range report.Steps {
		words[ids[s.Role]][s.Position] = s
	}
	writePortAddresses(b, words)
	if path == "" {
		b.WriteString("def main := Manifest.replay manifestBytes files declared\n")
		return nil, nil
	}

	var in struct {
		Format    string          `json:"format"`
		Manifest  string          `json:"manifest_sha256"`
		Roles     []portLog       `json:"roles"`
		Transport json.RawMessage `json:"transport"`
	}
	raw, err := readJSON(path, &in)
	if err != nil {
		return nil, err
	}
	if in.Format != "koto/port-calls/1" || in.Manifest != report.ManifestSHA256 || len(in.Roles) != len(roles) {
		return nil, fmt.Errorf("expected koto/port-calls/1 with the linked manifest digest and one history per participant")
	}
	c := &PortCut{Digest: verify.Digest(raw), Roles: make(map[string]trace.PortResult), Held: []Holding{}, InFlight: []Delivery{}, Next: []NextCommit{}}
	var rows, digests, slots, held, minima []string
	var positions []int
	for i, log := range in.Roles {
		r := &roles[i]
		if log.Name != r.Role.Name || log.Source != report.Sources[r.Role.Name] {
			return nil, fmt.Errorf("expected participant %q and its source digest at index %d", r.Role.Name, i)
		}
		var marks []string
		var mismatch error
		local, err := log.ReplayLinked(r.Protocol, report.Limit, func(event, position int) error {
			var mark string
			mark, mismatch = log.matchPoll(r.Protocol, words[i][position], event, ids)
			if mismatch == nil {
				marks = append(marks, mark)
			}
			return mismatch
		})
		if mismatch != nil {
			return nil, mismatch
		}
		if err != nil {
			return nil, fmt.Errorf("%s: %w", log.Name, err)
		}
		fmt.Fprintf(b, "namespace Role%d\n", i)
		b.WriteString(local.Certificate)
		fmt.Fprintf(b, "def row : Cut.Row := ⟨observed,[%s]⟩\nend Role%d\n", strings.Join(marks, ","), i)
		rows = append(rows, fmt.Sprintf("Role%d.row", i))
		digests = append(digests, fmt.Sprintf("%q", log.Source))
		slots = append(slots, r.LeanSlotNames())
		for _, slot := range local.Held {
			ticket := r.tokens[slot.Name]
			c.Held = append(c.Held, Holding{Ticket: ticket, Role: log.Name, Slot: slot.Name})
			held = append(held, fmt.Sprintf("⟨(%d,%s),%d⟩", i, lang.LeanResource(slot), ticket))
		}
		positions = append(positions, local.Position)
		c.Roles[log.Name] = local
		c.Polls += local.Polls
		c.Remaining += *local.Balance
		minima = append(minima, fmt.Sprint(local.MinimumEvents))
		c.MinimumEvents += local.MinimumEvents
	}
	var flight []string
	var exchanges []int
	waiting := make(map[string][]Occurrence)
	// A linked exchange has adjacent producer and consumer steps. They
	// need not be adjacent, or even both present, in the observed prefixes.
	for k, s := range report.Steps {
		if s.Peer == "" {
			continue
		}
		switch roles[ids[s.Role]].Code[s.Position].Op {
		case "send", "delegate":
		default:
			continue
		}
		t := report.Steps[k+1]
		sent := s.Position < c.Roles[s.Role].Position
		received := t.Position < c.Roles[t.Role].Position
		if received && !sent {
			return nil, fmt.Errorf("%s[%d] committed before %s[%d]", t.Role, t.Position, s.Role, s.Position)
		}
		if !sent && t.Position == c.Roles[t.Role].Position {
			waiting[t.Role] = append(waiting[t.Role], Occurrence{s.Role, s.Position})
		}
		if sent && !received {
			d := Delivery{Exchange: *s.Exchange, From: s.Role, Producer: s.Position, To: t.Role, Consumer: t.Position, Rank: s.Value}
			if s.Value == nil {
				d.Ticket = s.Token
			}
			c.InFlight = append(c.InFlight, d)
			exchanges = append(exchanges, d.Exchange)
			flight = append(flight, fmt.Sprintf("⟨⟨⟨%d,%d⟩,⟨%d,%d⟩⟩,%s,%d⟩", ids[t.Role], t.Position, ids[s.Role], s.Position, portNat(d.Rank), d.Ticket))
		}
	}
	var offers, addresses []string
	for i, r := range roles {
		local := c.Roles[r.Role.Name]
		if local.Returned != nil {
			continue
		}
		step := words[i][local.Position]
		a := NextCommit{
			Occurrence: Occurrence{step.Role, step.Position}, Op: r.Code[step.Position].Op,
			PortAddress: step.PortAddress, Rank: step.Value, Ticket: step.Token, RetriesLeft: local.RetriesLeft,
			WaitingFor: waiting[step.Role],
		}
		if local.Position == local.LoanLimit {
			a.BlockedBy = local.BlockedBy
		}
		a.CanCommit = len(a.WaitingFor) == 0 && len(a.BlockedBy) == 0
		c.Next = append(c.Next, a)
		offers = append(offers, a.lean(ids))
		addresses = append(addresses, "some "+a.PortAddress.lean())
	}
	c.Complete = len(c.Next) == 0
	fmt.Fprintf(b, "def rows : List Cut.Row := [%s]\ndef observedPositions : List Nat := %s\n", strings.Join(rows, ","), natList(positions))
	fmt.Fprintf(b, "theorem histories : Cut.aligned ports plan messages tickets %d rows = true := by decide\n#print axioms histories\n", report.Limit)
	fmt.Fprintf(b, "def held : List Holding := [%s]\ndef flight : List Cut.Delivery := [%s]\n", strings.Join(held, ","), strings.Join(flight, ","))
	fmt.Fprintf(b, `theorem flightAddresses : (%s : List Nat).map (fun i => (Cut.graph plan).edges[i]?) =
    flight.map (fun d => some d.edge) := by decide
#print axioms flightAddresses
def offers : List Cut.Next := [%s]
theorem nextCommits : Cut.frontier plan messages tickets rows = some offers := by decide
#print axioms nextCommits
theorem nextAddresses : offers.map (fun a =>
    addresses[a.here.lane]?.bind fun word => word[a.here.index]?) = [%s] := by decide
#print axioms nextAddresses
`, natList(exchanges), strings.Join(offers, ","), strings.Join(addresses, ","))
	b.WriteString("def services := rows.map Cut.Row.service\n")
	fmt.Fprintf(b, "theorem charges : (services.map spent).sum = %d ∧ (services.map (fun s => charge s.residual)).sum = %d ∧ (services.map allowance).sum = %d := by decide\n#print axioms charges\n", c.Polls, c.Remaining, report.Bound)
	fmt.Fprintf(b, portCutProof, strings.Join(minima, ","), c.MinimumEvents)
	c.planRounds(b, roles, ids, report.Steps)
	b.WriteString("def callsBytes : ByteArray := ")
	lang.WriteSourceBytes(b, string(raw))
	args := fmt.Sprintf("manifestBytes files declared callsBytes %q [%s] [%s] rows (plan := plan)", report.ManifestSHA256, strings.Join(digests, ","), strings.Join(slots, ","))
	if in.Transport == nil {
		fmt.Fprintf(b, "\ndef main := Cut.replay %s\n", args)
	} else {
		c.HasTransport = true
		if err := writeTransport(b, in.Transport); err != nil {
			return nil, err
		}
		fmt.Fprintf(b, "def main := Transport.exportReport routing rows wire rounds.flatten (fun obs => Cut.replayWith obs %s)\n", args)
	}
	return c, nil
}

func portNat[N int | uint32](v *N) string {
	if v == nil {
		return "none"
	}
	return fmt.Sprintf("some %d", *v)
}

func portMark(ids map[string]int, op, peer string, ticket int) string {
	p := "none"
	if peer != "" {
		p = fmt.Sprintf("some %d", ids[peer])
	}
	return fmt.Sprintf("⟨%q,%s,%d⟩", op, p, ticket)
}

func (a NextCommit) lean(ids map[string]int) string {
	var pending []string
	for _, p := range a.WaitingFor {
		pending = append(pending, fmt.Sprintf("⟨%d,%d⟩", ids[p.Role], p.Position))
	}
	return fmt.Sprintf("⟨⟨%d,%d⟩,(%s,%s),%d,[%s],%s,%t⟩", ids[a.Role], a.Position,
		portMark(ids, a.Op, a.Peer, a.Ticket), portNat(a.Rank), a.RetriesLeft,
		strings.Join(pending, ","), leanLoanKeys(a.BlockedBy), a.CanCommit)
}

// Local replay has checked the worker, operation, credit, rank range and loans.
func (log portLog) matchPoll(p *lang.Protocol, want PortStep, i int, ids map[string]int) (string, error) {
	e := log.Events[i]
	call := &p.Code[want.Position]
	if e.Peer != want.Peer {
		return "", fmt.Errorf("%s: %s event %d: expected peer %q, got %q", call.Position, log.Name, i, want.Peer, e.Peer)
	}
	if e.Exchange != nil {
		if want.Exchange == nil {
			return "", fmt.Errorf("%s: %s event %d: %s has no exchange", call.Position, log.Name, i, e.Op)
		}
		if *e.Exchange != *want.Exchange {
			return "", fmt.Errorf("%s: %s event %d: expected exchange %d, got %d", call.Position, log.Name, i, *want.Exchange, *e.Exchange)
		}
	}
	ticket := 0
	if *e.Control == "ok" {
		if want.Value != nil && *want.Value != *e.Value {
			return "", fmt.Errorf("%s: %s event %d: %w", call.Position, log.Name, i,
				p.RankMismatch(call.Type, *want.Value, *e.Value, e.Peer))
		}
		ticket = want.Token
	}
	if ticket == 0 && e.Ticket != nil || ticket != 0 && (e.Ticket == nil || *e.Ticket != ticket) {
		return "", fmt.Errorf("%s: %s event %d: wrong ownership ticket", call.Position, log.Name, i)
	}
	return portMark(ids, e.Op, e.Peer, ticket), nil
}

const portCutProof = `theorem recorded : Cut.positions rows = observedPositions := by decide
#print axioms recorded
theorem pendingDeliveries : Cut.deliveries plan rows = some flight := by decide
#print axioms pendingDeliveries
theorem locations : Cut.reported rows flight held ∧
    (Cut.custody ports plan tickets observedPositions).Perm (Cut.places held flight) := by
  unfold Cut.reported
  decide
#print axioms locations
theorem continuations : Cut.Realizable ports plan messages tickets rows :=
  (Cut.realizable_iff compatible histories (by decide)).mp (by rw [recorded]; decide)
#print axioms continuations
theorem jointHistory : Cut.Match.Joint ports plan messages tickets rows :=
  (Cut.Match.joint_iff compatible histories (by decide)).mp (by rw [recorded]; decide)
#print axioms jointHistory
def matchStart := Cut.Match.startAt plan messages tickets rows
theorem matchValid : Cut.Match.Valid (Cut.graph plan) (outcome ports plan messages) matchStart :=
  Cut.Match.start_valid compatible histories continuations
#print axioms matchValid
theorem roleEvents : matchStart.map Cut.Match.Role.work = [%s] := by decide
#print axioms roleEvents
def minimumEvents : Nat := %d
theorem remainingEvents : Cut.Match.work matchStart = minimumEvents :=
  congrArg List.sum roleEvents
#print axioms remainingEvents
theorem recovery {past state} (path : Cut.Match.Run (Cut.graph plan) matchStart past state) (k : Nat) :
    (∃ es final, Cut.Match.Run (Cut.graph plan) state es final ∧
      Cut.Match.Done (outcome ports plan messages) final ∧ past.length + es.length ≤ k) ↔
    minimumEvents + Cut.Match.overhead past ≤ k := by
  rw [Cut.Match.continuation matchValid path,remainingEvents]
#print axioms recovery
theorem reachable :
    Koto.Lifetime.Causal.Schedulable (Cut.graph plan).edges (fun _ => 0) (Cut.counts (Cut.positions rows)) ∧
    Koto.Lifetime.Causal.Schedulable (Cut.graph plan).edges (Cut.counts (Cut.positions rows)) (Cut.graph plan).limit :=
  ⟨continuations.1, continuations.2.1⟩
#print axioms reachable
theorem serviceBound : (services.map spent).sum + (services.map (fun s => charge s.residual)).sum ≤
    (services.map allowance).sum := Cut.residual_cost services
#print axioms serviceBound
`
