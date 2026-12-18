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
	Digest       string                      `json:"calls_sha256"`
	Roles        map[string]trace.PortResult `json:"roles"`
	Held         []Holding                   `json:"held"`
	InFlight     []Delivery                  `json:"in_flight"`
	Next         []NextCommit                `json:"next"`
	Rounds       [][]string                  `json:"rounds"`
	LoanLimits   []LoanLimit                 `json:"loan_limits"`
	Polls        int                         `json:"polls"`
	Remaining    uint64                      `json:"remaining_bound"`
	Complete     bool                        `json:"complete"`
	HasTransport bool                        `json:"-"`
	Transport    json.RawMessage             `json:"transport,omitempty"`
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
	Op          string       `json:"op"`
	Peer        string       `json:"peer,omitempty"`
	Rank        *uint32      `json:"rank,omitempty"`
	Ticket      int          `json:"ticket,omitempty"`
	RetriesLeft uint32       `json:"retries_left"`
	WaitingFor  []Occurrence `json:"waiting_for,omitempty"`
	BlockedBy   []trace.Key  `json:"blocked_by,omitempty"`
	CanCommit   bool         `json:"can_commit"`
}

func checkPortCut(b *strings.Builder, path string, roles []portRole, ids map[string]int, report PortReport) (*PortCut, error) {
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
	words := make([][]PortStep, len(roles))
	for _, s := range report.Steps {
		i := ids[s.Role]
		words[i] = append(words[i], s)
	}
	c := &PortCut{Digest: verify.Digest(raw), Roles: make(map[string]trace.PortResult), Held: []Holding{}, InFlight: []Delivery{}, Next: []NextCommit{}}
	var rows, digests, slots, held []string
	var positions []int
	for i, log := range in.Roles {
		r := &roles[i]
		if log.Name != r.Role.Name || log.Source != report.Sources[r.Role.Name] {
			return nil, fmt.Errorf("expected participant %q and its source digest at index %d", r.Role.Name, i)
		}
		local, err := log.ReplayLinked(r.Protocol, report.Limit)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", log.Name, err)
		}
		marks, err := log.match(r.Protocol, words[i], ids)
		if err != nil {
			return nil, err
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
	}
	var flight []string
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
			d := Delivery{From: s.Role, Producer: s.Position, To: t.Role, Consumer: t.Position, Rank: s.Value}
			if s.Value == nil {
				d.Ticket = s.Token
			}
			c.InFlight = append(c.InFlight, d)
			flight = append(flight, fmt.Sprintf("⟨⟨⟨%d,%d⟩,⟨%d,%d⟩⟩,%s,%d⟩", ids[t.Role], t.Position, ids[s.Role], s.Position, portRank(d.Rank), d.Ticket))
		}
	}
	var offers []string
	for i, r := range roles {
		local := c.Roles[r.Role.Name]
		if local.Returned != nil {
			continue
		}
		step := words[i][local.Position]
		a := NextCommit{
			Occurrence: Occurrence{step.Role, step.Position}, Op: r.Code[step.Position].Op,
			Peer: step.Peer, Rank: step.Value, Ticket: step.Token, RetriesLeft: local.RetriesLeft,
			WaitingFor: waiting[step.Role],
		}
		if local.Position == local.LoanLimit {
			a.BlockedBy = local.BlockedBy
		}
		a.CanCommit = len(a.WaitingFor) == 0 && len(a.BlockedBy) == 0
		c.Next = append(c.Next, a)
		offers = append(offers, a.lean(ids))
	}
	c.Complete = len(c.Next) == 0
	fmt.Fprintf(b, "def rows : List Cut.Row := [%s]\ndef observedPositions : List Nat := %s\n", strings.Join(rows, ","), natList(positions))
	fmt.Fprintf(b, "theorem histories : Cut.aligned ports plan messages tickets %d rows = true := by decide\n#print axioms histories\n", report.Limit)
	fmt.Fprintf(b, "def held : List Holding := [%s]\ndef flight : List Cut.Delivery := [%s]\n", strings.Join(held, ","), strings.Join(flight, ","))
	fmt.Fprintf(b, "theorem nextCommits : Cut.frontier plan messages tickets rows = some [%s] := by decide\n#print axioms nextCommits\n", strings.Join(offers, ","))
	b.WriteString("def services := rows.map Cut.Row.service\n")
	fmt.Fprintf(b, "theorem charges : (services.map spent).sum = %d ∧ (services.map (fun s => charge s.residual)).sum = %d ∧ (services.map allowance).sum = %d := by decide\n#print axioms charges\n", c.Polls, c.Remaining, report.Bound)
	b.WriteString(portCutProof)
	c.planRounds(b, roles, ids, report.Steps)
	b.WriteString("def callsBytes : ByteArray := ")
	lang.WriteSourceBytes(b, string(raw))
	args := fmt.Sprintf("manifestBytes files declared callsBytes %q [%s] [%s] rows", report.ManifestSHA256, strings.Join(digests, ","), strings.Join(slots, ","))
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

func portRank(v *uint32) string {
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
		portMark(ids, a.Op, a.Peer, a.Ticket), portRank(a.Rank), a.RetriesLeft,
		strings.Join(pending, ","), leanLoanKeys(a.BlockedBy), a.CanCommit)
}

// Local replay has already checked the current worker, operation, credit,
// rank range and lifetime ledger. Here the reference is the paired word.
func (log portLog) match(p *lang.Protocol, word []PortStep, ids map[string]int) ([]string, error) {
	pos := 0
	var marks []string
	for i, e := range log.Events {
		if e.Kind != "poll" {
			continue
		}
		want := word[pos]
		if e.Peer != want.Peer {
			return nil, fmt.Errorf("%s event %d: expected peer %q, got %q", log.Name, i, want.Peer, e.Peer)
		}
		ticket := 0
		if *e.Control == "ok" {
			if want.Value != nil && *want.Value != *e.Value {
				typ := p.Code[want.Position].Type
				return nil, fmt.Errorf("%s event %d: expected %s from %s, got %s", log.Name, i,
					p.FormatRank(typ, *want.Value), e.Peer, p.FormatRank(typ, *e.Value))
			}
			ticket = want.Token
			pos++
		}
		if ticket == 0 && e.Ticket != nil || ticket != 0 && (e.Ticket == nil || *e.Ticket != ticket) {
			return nil, fmt.Errorf("%s event %d: wrong ownership ticket", log.Name, i)
		}
		marks = append(marks, portMark(ids, e.Op, e.Peer, ticket))
	}
	return marks, nil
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
theorem reachable :
    Koto.Lifetime.Causal.Schedulable (Cut.graph plan).edges (fun _ => 0) (Cut.counts (Cut.positions rows)) ∧
    Koto.Lifetime.Causal.Schedulable (Cut.graph plan).edges (Cut.counts (Cut.positions rows)) (Cut.graph plan).limit :=
  (Cut.reachable_iff plan _).mp (by rw [recorded]; decide)
#print axioms reachable
theorem serviceBound : (services.map spent).sum + (services.map (fun s => charge s.residual)).sum ≤
    (services.map allowance).sum := Cut.residual_cost services
#print axioms serviceBound
`
