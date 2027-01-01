// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

type offeredPoll struct {
	Position *int `json:"position"`
	replyFields
}

type command struct {
	Offer  *offeredPoll `json:"offer,omitempty"`
	Op     string       `json:"op"`
	Event  *int         `json:"event,omitempty"`
	Ticket *uint64      `json:"ticket,omitempty"`
}

// Cutover accounts for worker attempts at a surviving physical custodian.
type Cutover struct {
	Grants    int    `json:"grants"`
	Stale     int    `json:"stale_proposals"`
	Refused   int    `json:"refused_proposals"`
	Ticket    uint64 `json:"final_ticket"`
	commands  []string
	hasOffers bool
}

func checkCutover(physical *sourceCursor, in *input, loans map[Key][]lang.Resource) (*Cutover, error) {
	// Replay from the entry with the same checked addresses and a fresh ledger.
	cursor := &sourceCursor{program: physical.program, code: physical.code}
	var state ledger
	var next int
	result := new(Cutover)
	for i, c := range in.Cutover {
		k := -1
		if c.Event != nil {
			k = *c.Event
			if k < 0 || k >= len(in.Events) {
				return nil, fmt.Errorf("cutover row %d: invalid physical event index", i+1)
			}
		}
		switch c.Op {
		case "take", "take-drained":
			if k >= 0 || c.Ticket != nil || c.Offer != nil {
				return nil, fmt.Errorf("cutover row %d: %s has no operands", i+1, c.Op)
			}
			grant := ".take"
			if c.Op == "take-drained" {
				if live := state.pending(); len(live) != 0 {
					return nil, fmt.Errorf("cutover row %d: I/O custodian still holds live request %s", i+1, live[len(live)-1])
				}
				grant = ".takeDrained"
			}
			result.commands = append(result.commands, grant)
			result.Grants++
			result.Ticket++
			continue
		case "host":
			if k < 0 || c.Offer != nil || c.Ticket != nil || in.Events[k].Kind == "poll" {
				return nil, fmt.Errorf("cutover row %d: host requires a physical host event only", i+1)
			}
			result.commands = append(result.commands, fmt.Sprintf("(.host %d)", k))
			if k != next {
				return nil, fmt.Errorf("cutover row %d: host event %d, expected %d", i+1, k, next)
			}
			if err := state.host(loans, in.Events[k]); err != nil {
				return nil, fmt.Errorf("cutover row %d: %w", i+1, err)
			}
		case "poll":
			if c.Ticket == nil {
				return nil, fmt.Errorf("cutover row %d: poll requires a ticket", i+1)
			}
			t := *c.Ticket
			e, cmd, err := c.proposal(cursor, in.Events, k, t)
			if err != nil {
				return nil, fmt.Errorf("cutover row %d: %w", i+1, err)
			}
			if c.Offer != nil {
				result.hasOffers = true
			}
			result.commands = append(result.commands, cmd)
			switch {
			case t > result.Ticket:
				return nil, fmt.Errorf("cutover row %d: ticket %d has not been issued", i+1, t)
			case t < result.Ticket:
				result.Stale++
				continue
			case cursor.done() || cursor.action().Offer() != e.site.action.Offer():
				result.Refused++
				continue
			}
			reply := e.observation()
			if err := cursor.poll(loans, &state, reply); err != nil {
				result.Refused++
				continue
			}
			if k >= 0 && k != next {
				return nil, fmt.Errorf("cutover row %d: accepted poll %d, expected %d", i+1, k, next)
			}
			if k < 0 && (next >= len(in.Events) || !in.Events[next].matches(e.site, reply)) {
				return nil, fmt.Errorf("cutover row %d: accepted offer disagrees with physical event %d", i+1, next)
			}
			result.Ticket++
		default:
			return nil, fmt.Errorf("cutover row %d: unknown operation %q", i+1, c.Op)
		}
		next++
	}
	if next != len(in.Events) {
		return nil, fmt.Errorf("cutover covers %d of %d physical events", next, len(in.Events))
	}
	if cursor.code != nil && result.hasOffers {
		// Only direct offers name a separate instruction. Indexed polls
		// already refer to the checked physical event.
		for i, c := range in.Cutover {
			if c.Offer == nil {
				result.commands[i] = "(" + result.commands[i] + ", false)"
			}
		}
	}
	return result, nil
}

// Only a successful receive binds a value. A bound false must remain
// distinct from the default bit of a discarded receive.
func (e event) matches(site pollSite, reply observation) bool {
	return e.Kind == "poll" && e.site.action.Offer() == site.action.Offer() &&
		e.observation() == reply && (reply.control != "ok" || e.site.binds == site.binds)
}

// A position names an action in the checked image, even if it has never
// committed. Indexed commands retain the original physical event position.
func (c command) proposal(cursor *sourceCursor, events []event, k int, ticket uint64) (event, string, error) {
	if c.Offer == nil {
		if k < 0 || events[k].Kind != "poll" {
			return event{}, "", fmt.Errorf("poll requires a physical poll index or an offer")
		}
		return events[k], fmt.Sprintf("(.poll %d %d)", ticket, k), nil
	}
	if k >= 0 || c.Offer.Position == nil {
		return event{}, "", fmt.Errorf("an offer requires its own source position and excludes an event index")
	}
	pc := *c.Offer.Position
	site := cursor.offerAt(pc)
	if site.action == nil {
		return event{}, "", fmt.Errorf("position %d does not offer a source action", pc)
	}
	if err := c.Offer.check(site.binds); err != nil {
		return event{}, "", err
	}
	e := event{Kind: "poll", site: site, replyFields: c.Offer.replyFields}
	if cursor.code != nil {
		return e, fmt.Sprintf("((offerAt %d %t %d %s).get (by decide))", pc, site.binds, ticket, e.observation().lean(true)), nil
	}
	return e, fmt.Sprintf("(.offer %d ((offerAt %d %t).get (by decide)) %s)", ticket, pc, site.binds, e.observation().lean(true)), nil
}

func writeCutover(b *strings.Builder, c *Cutover, budget *Budget, branch bool) {
	if c == nil {
		return
	}
	events, final := "events", "finalState"
	initial := "⟨⟨BranchCertificate.program, BranchCertificate.initial⟩, {}⟩"
	if !branch {
		events, final = "(events.map BranchExecution.embedEvent)", "(BranchExecution.embedState finalState)"
		initial = "(BranchExecution.embedState ⟨⟨Certificate.program, Certificate.initial⟩, {}⟩)"
	}
	fmt.Fprintf(b, "def cutStart : BranchExecution.State := %s\n", initial)
	fmt.Fprintf(b, "def cutEnd : Cutover.State := ⟨%s, %d⟩\n", final, c.Ticket)
	fmt.Fprintf(b, "def cutEvents : List BranchExecution.Event := %s\n", events)
	if branch && c.hasOffers {
		writeBranchSchedule(b, c.commands)
	} else {
		if c.hasOffers {
			b.WriteString(`def offerAt (pc : Nat) (binds : Bool) : Option Sequence.Action :=
  if binds then none else Certificate.target.code[pc]?
`)
		}
		fmt.Fprintf(b, "def schedule : List Cutover.Command := [%s]\n", strings.Join(c.commands, ", "))
	}
	fmt.Fprintf(b, "def counts : Cutover.Counts := ⟨%d,%d,%d⟩\n", c.Grants, c.Stale, c.Refused)
	b.WriteString(`theorem scheduled : Cutover.replay loans cutEvents ⟨cutStart,0⟩ 0 {} schedule =
    some (cutEnd,cutEvents.length,counts) := by decide
theorem recovered : ∃ packets, Cutover.decodePackets cutEvents schedule = some packets ∧
    Cutover.Run loans ⟨cutStart,0⟩ packets cutEvents cutEnd ∧
    BranchExecution.execute loans cutStart cutEvents = some cutEnd.endpoint := Cutover.checked_packets scheduled
#print axioms scheduled
#print axioms recovered
`)
	if budget == nil {
		return
	}
	proof := "budget_checked"
	if !branch {
		proof = "by simpa only [retryLimit, retryCredit, cutEvents, Cutover.Progress.observations_embed] using budget_checked"
	}
	fmt.Fprintf(b, "def retryLimit : Nat := %d\ndef retryCredit : Nat := %d\n", budget.MaxNoncommitting, budget.RemainingCredit)
	fmt.Fprintf(b, "theorem inherited_credit : Sequence.pollBudget retryLimit retryLimit (Cutover.Progress.observations cutEvents) = some retryCredit := %s\n", proof)
	b.WriteString(`theorem resumed_budget (run : Cutover.Run loans cutEnd packets future last)
    (pending : Cutover.Progress.Pending future) :
    ∃ ps, Cutover.decodePackets cutEvents schedule = some ps ∧
      Cutover.Run loans ⟨cutStart,0⟩ (ps ++ packets) (cutEvents ++ future) last ∧
      ∀ left, Sequence.pollBudget retryLimit retryLimit (Cutover.Progress.observations (cutEvents ++ future)) =
        some left ↔ (Cutover.Progress.observations future).length + left = retryCredit :=
  Cutover.Progress.scheduled_suffix scheduled inherited_credit run pending
def checkRetry (g : RetryPolicy.Graph n) (x : Fin n) : Option Bool :=
  Cutover.Progress.checkPolicy cutEnd retryCredit g x
theorem retry_policy (g : RetryPolicy.Graph n) (x : Fin n) (single : Cutover.Progress.perPacket g = true) :
    checkRetry g x = some true ↔ Cutover.Progress.Fits loans cutEnd (RetryPolicy.edges g) x cutEvents retryLimit :=
  Cutover.Progress.checkPolicy_iff inherited_credit single
#print axioms inherited_credit
#print axioms resumed_budget
#print axioms retry_policy
`)
}

// Branch.Reply has a bit even for a discarded receive. Keep the offered
// instruction's binding until Lean has compared it with the reached source.
func writeBranchSchedule(b *strings.Builder, commands []string) {
	b.WriteString(`def offerAt (pc : Nat) (binds : Bool) (ticket : Nat) (r : Branch.Reply) :
    Option (Cutover.Command × Bool) :=
  match BranchCertificate.target[pc]?, binds with
  | some (.action a _), false => some (.offer ticket a r, false)
  | some (.receive _ _), true => some (.offer ticket (.recv .bool) r, true)
  | _, _ => none
def readSchedule (s : Cutover.State) :
    List (Cutover.Command × Bool) → Option (List Cutover.Command)
  | [] => some []
  | (cmd, binds) :: rest => do
    let (packet, _) ← cmd.resolve cutEvents
    let (next, out) ← Cutover.deliver loans s packet
    if let (.offer .., some (.poll (.recv .bool) ⟨⟨_, .ok⟩, _⟩)) := (cmd, out) then
      guard (binds == (s.endpoint.source.program matches .receive ..))
    return cmd :: (← readSchedule next rest)
`)
	fmt.Fprintf(b, "def submitted : List (Cutover.Command × Bool) := [%s]\n", strings.Join(commands, ", "))
	b.WriteString(`theorem bindings : (readSchedule ⟨cutStart,0⟩ submitted).isSome := by decide
#print axioms bindings
def schedule := (readSchedule ⟨cutStart,0⟩ submitted).get bindings
`)
}
