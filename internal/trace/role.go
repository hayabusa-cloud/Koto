// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"fmt"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
)

// RoleResult describes a cut through a possibly infinite execution.
// Pending polls count as offers. Host events never advance the role.
type RoleResult struct {
	Position    int            `json:"position"`
	Offers      []int          `json:"offers"`
	Next        int            `json:"next_offer"`
	SourceDone  bool           `json:"source_done"`
	Held        []string       `json:"owned"`
	Retired     []string       `json:"retired_resources"`
	Live        []Key          `json:"live_requests"`
	BlockedBy   []Key          `json:"blocked_by"`
	Remaining   *uint64        `json:"remaining_credit,omitempty"`
	Captures    *CaptureReport `json:"captures,omitempty"`
	ServiceSpan *int           `json:"service_span,omitempty"`
	Frame       *FrameReport   `json:"frame_slot,omitempty"`
	Inventory   *Inventory     `json:"inventory,omitempty"`
	Certificate string         `json:"-"`
	Committed   []bool         `json:"-"` // wire bits for a linked recording
}

// A role exchanges Bool slots and returns Unit. Lean checks these tags
// against the portable ABI for every poll and the final address.
func roleOffer(row lang.Instruction) int {
	if row.Kind == "return" {
		return 0
	}
	switch row.Action.Kind {
	case "send":
		if row.Action.Value.Bool {
			return 5
		}
		return 4
	case "recv":
		return 7
	case "close":
		return 8
	case "release":
		return 9 + row.Action.Resource
	}
	panic("unknown role instruction")
}

// Match the operation before interpreting its reply or pairing a release.
// Pending polls consume a recorded offer even when the address stays put.
func (r *RoleResult) recordOffer(role *lang.Role, sourcePC int, recorded []int) error {
	pc := role.Address(sourcePC)
	tag := roleOffer(role.Code[pc])
	n := len(r.Offers)
	if recorded == nil || n < len(recorded) && recorded[n] == tag {
		r.Offers = append(r.Offers, tag)
		return nil
	}
	op := role.Program.DescribeOffer(role.Code[pc])
	at := role.Expansion().PollPosition(sourcePC)
	where := at.String()
	if role.Image {
		where = fmt.Sprintf("%s (embedded source %d:%d)", at.Filename, at.Line, at.Column)
	}
	if n == len(recorded) {
		return fmt.Errorf("missing offer for poll %d at position %d (%s at %s)", n+1, pc, op, where)
	}
	return fmt.Errorf("position %d offers %d, recorded %d (%s at %s)", pc, tag, recorded[n], op, where)
}

func resourceNames(rs []lang.Resource) []string {
	names := make([]string, len(rs))
	for i, r := range rs {
		names[i] = r.Name
	}
	return names
}

// CheckRole applies the usual request ledger to a cyclic graph. The
// certificate independently checks the recording, source, table and host.
func CheckRole(role *lang.Role, data []byte) (RoleResult, error) {
	return checkRole(role, data, nil)
}

// CheckMember gives the linker a separately named proof and the actual
// committed bits in session order. Pending receive placeholders are erased.
func CheckMember(role *lang.Role, data []byte, index int) (RoleResult, error) {
	return checkRole(role, data, &index)
}

func checkRole(role *lang.Role, data []byte, member *int) (RoleResult, error) {
	var in struct {
		input
		Owner  []ownerEvent `json:"owner_events"`
		Offers []int        `json:"offers"`
		Frame  *frameSlot   `json:"frame_slot"`
		Busy   [][]string   `json:"busy"`
	}
	if err := jsoninput.ReadNonNull(bytes.NewReader(data), &in); err != nil {
		return RoleResult{}, fmt.Errorf("trace JSON: %w", err)
	}
	if in.Events == nil || in.Requests == nil {
		return RoleResult{}, fmt.Errorf("trace requires requests and events arrays")
	}
	if in.Cutover != nil || in.Permissions != nil {
		return RoleResult{}, fmt.Errorf("cutover and permissions require a sequence or branch trace")
	}
	if in.Owner != nil && in.Captures != nil {
		return RoleResult{}, fmt.Errorf("capture positions require one ordered event history")
	}
	if in.Busy != nil {
		for i := range in.Requests {
			if in.Requests[i].Loans != nil {
				return RoleResult{}, fmt.Errorf("request %d: omit loans when supplying busy readings", i+1)
			}
			in.Requests[i].Loans = []string{}
		}
	}
	p := role.Program
	resources, loans, err := in.bindings(p)
	if err != nil {
		return RoleResult{}, err
	}
	for _, q := range in.Requests {
		if q.Class != "" || q.Entry != "" {
			return RoleResult{}, fmt.Errorf("request classes and entries require a sequence or branch trace")
		}
	}
	captures, err := resolveCaptures(&in.input)
	if err != nil {
		return RoleResult{}, err
	}
	r := RoleResult{Offers: []int{}, BlockedBy: []Key{}, Captures: captures}
	if in.Busy != nil {
		r.Inventory, err = inferLoans(&in.input, in.Owner, in.Busy, resources, loans)
		if err != nil {
			return RoleResult{}, err
		}
	}
	// Follow the actual source branch even when several branches share
	// an installed instruction. The certificate checks the projected cut.
	source := role.Expansion()
	c := &sourceCursor{program: source.Program, code: source.Code}
	var state ledger
	var credit uint64
	if in.MaxNoncommitting != nil {
		credit = *in.MaxNoncommitting
		r.Remaining = &credit
	}
	encoded := make([]string, 0, len(in.Events)+len(in.Owner))
	history := roleHistory{events: in.Events, owner: in.Owner}
	if in.Owner != nil && in.Frame != nil {
		if len(in.Frame.Blocks) != len(in.Events)+1 {
			return RoleResult{}, fmt.Errorf("frame_slot requires one reading per poll and one at the cut")
		}
		history.blocks = in.Frame.Blocks
		in.Events = make([]event, 0, cap(encoded))
	}
	for i := 0; len(history.events) != 0 || len(history.owner) != 0; i++ {
		e, err := history.next(c)
		if err != nil {
			return RoleResult{}, fmt.Errorf("after %d polls: %w", len(r.Offers), err)
		}
		pc := role.Address(c.position)
		if e.Kind == "poll" && !c.done() {
			if err := r.recordOffer(role, c.position, in.Offers); err != nil {
				return RoleResult{}, fmt.Errorf("event %d: %w", i+1, err)
			}
			if in.Owner != nil {
				if err := history.workerPoll(c, e); err != nil {
					return RoleResult{}, fmt.Errorf("poll %d at position %d: %w", len(r.Offers), pc, err)
				}
			}
		}
		label, err := c.step(loans, &state, e)
		if err != nil {
			if blocked, ok := err.(*blockedRelease); ok {
				blocked.at = source.PollPosition(c.position)
			}
			return RoleResult{}, fmt.Errorf("event %d (%s) at position %d: %w", i+1, e.Kind, pc, err)
		}
		encoded = append(encoded, label)
		if history.blocks != nil {
			in.Events = append(in.Events, e)
		}
		if e.Kind != "poll" {
			continue
		}
		if member != nil && *e.Control == "ok" {
			switch action := role.Code[pc].Action; action.Kind {
			case "send":
				r.Committed = append(r.Committed, action.Value.Bool)
			case "recv":
				r.Committed = append(r.Committed, *e.Value)
			}
		}
		if in.MaxNoncommitting != nil {
			if *e.Control == "ok" {
				credit = *in.MaxNoncommitting
			} else if credit == 0 {
				return RoleResult{}, fmt.Errorf("event %d (poll): graph position %d exceeds max_noncommitting %d", i+1, pc, *in.MaxNoncommitting)
			} else {
				credit--
			}
		}
	}
	if len(in.Offers) > len(r.Offers) {
		return RoleResult{}, fmt.Errorf("extra offer after %d polls", len(r.Offers))
	}
	if in.Owner != nil {
		r.ServiceSpan = new(max(history.workerTime, history.ownerTime))
	}
	state.finish()
	r.Position = role.Address(c.position)
	r.Next, r.SourceDone = roleOffer(role.Code[r.Position]), c.done()
	// All terminal paths release the declared slots in order.
	held := p.Resources[len(state.retired):]
	r.Held, r.Retired = resourceNames(held), resourceNames(state.retired)
	r.Live = append([]Key{}, state.live...)
	if !c.done() && c.action().Kind == "release" {
		slot := p.Resources[c.action().Resource]
		if captures != nil {
			captures.NextRelease = captures.releaseDemand(slot, state.live, loans)
		}
		for q := range borrowers(state.live, loans, slot) {
			r.BlockedBy = append(r.BlockedBy, q)
		}
	}
	if in.Frame != nil {
		r.Frame, err = in.Frame.check(resources, loans, in.Events, r.Offers)
		if err != nil {
			return RoleResult{}, fmt.Errorf("frame slot: %w", err)
		}
	}
	r.Certificate = r.certificate(role, data, &in.input, loans, encoded, state, member)
	return r, nil
}

func (r RoleResult) certificate(role *lang.Role, data []byte, in *input, loans map[Key][]lang.Resource, encoded []string, state ledger, member *int) string {
	p := role.Program
	var b strings.Builder
	name := "Koto.RoleTrace"
	if member == nil {
		b.WriteString("import Proof.RoleReceipts\n")
		b.WriteString(role.Certificate(role.Code, false, false))
		fmt.Fprintf(&b, "namespace %s\n", name)
	} else {
		name = fmt.Sprintf("Koto.Record%d", *member)
		fmt.Fprintf(&b, "namespace %s\nopen Member%d\n", name, *member)
	}
	b.WriteString("open Role.Execution\n")
	writeEvents(&b, in.Requests, loans, encoded)
	fmt.Fprintf(&b, "def pc : Nat := %d\ndef finalHost : Installed.Host := ⟨%s,\n", r.Position, list(p.Resources[len(state.retired):], lang.LeanResource))
	fmt.Fprintf(&b, "  { issued := %s, live := %s, results := %s, cancellations := %s, retired := %s }⟩\n",
		list(state.issued, leanKey), list(state.live, leanKey), list(state.results, leanKey), list(state.cancellations, leanKey), list(state.retired, lang.LeanResource))
	b.WriteString(`theorem dispatch : Installed.drive (EndpointTarget.table code) slots 0 events = some pc := by decide +kernel
theorem settlement : Installed.replay loans (initial spec) events = some finalHost := by rfl
theorem safe : Result spec code entries slots loans events pc finalHost :=
  soundness checked schema dispatch settlement
theorem kernel_execution : Role.Recursive.Executes spec entries loans events finalHost :=
  (Role.Recursive.exact_iff checked schema).mpr ⟨⟨pc,dispatch⟩,settlement⟩
#print axioms safe
#print axioms kernel_execution
`)
	if r.ServiceSpan != nil {
		b.WriteString(`theorem any_order : Role.Sites.Verified spec code entries slots loans events pc finalHost :=
  Role.Sites.every_order checked schema dispatch settlement
#print axioms any_order
`)
		fmt.Fprintf(&b, "theorem service_span : Role.Sites.span events = %d := by decide +kernel\n", *r.ServiceSpan)
	}
	fmt.Fprintf(&b, "theorem offered : offers events = %s := by decide +kernel\n", list(r.Offers, strconv.Itoa))
	fmt.Fprintf(&b, "theorem next : ((EndpointTarget.table code)[pc]?.map (·.offer)) = some %d := by decide +kernel\n", r.Next)
	fmt.Fprintf(&b, "theorem waiting : blockers slots loans finalHost %d = %s := by decide +kernel\n", r.Next, list(r.BlockedBy, leanKey))
	limit, physical := "none", "none"
	if in.MaxNoncommitting != nil {
		n := *in.MaxNoncommitting
		limit = fmt.Sprintf("(some %d)", n)
		fmt.Fprintf(&b, "theorem budget : Sequence.pollBudget %d %d ((events.flatMap BranchExecution.Event.replies).map (·.observation)) = some %d := by decide +kernel\n", n, n, *r.Remaining)
	}
	if r.Captures != nil {
		writeCaptureEvents(&b, r.Captures, "BranchExecution")
		if row := r.Captures.NextRelease; row != nil {
			fmt.Fprintf(&b, "theorem release_demand : Installed.decode slots %d = some (.release %s) ∧\n  CapturedRelease.demand loans finalHost.ledger.live %s (CapturedRelease.terminalAt unread) = %s := by decide +kernel\n",
				r.Next, lang.LeanResource(row.slot), lang.LeanResource(row.slot), row.leanTerminals())
			b.WriteString("#print axioms release_demand\n")
		}
		physical = "(some physical)"
	}
	frame := "none"
	if r.Frame != nil {
		r.Frame.writeProof(&b, r.Next)
		frame = "(some frameSlot)"
	}
	busy := "none"
	if r.Inventory != nil {
		r.Inventory.writeProof(&b, r.ServiceSpan != nil)
		busy = "(some samples)"
	}
	b.WriteString("def recording : ByteArray := ")
	lang.WriteSourceBytes(&b, string(data))
	names := list(p.Resources, func(res lang.Resource) string { return strconv.Quote(res.Name) })
	if member == nil {
		fmt.Fprintf(&b, "\nend Koto.RoleTrace\nopen Koto.RoleTrace\ndef main (args : List String) := Koto.Role.Recording.replay witness code %t recording spec %s loans events %s %s args %s %s\n", role.Image, names, limit, physical, frame, busy)
	} else {
		fmt.Fprintf(&b, "\ndef inputFile (name : String) (messages : List Role.Cut.Message) (s : Role.Cut.Sample) : Role.Cut.Input :=\n  ⟨name,messages,s,witness,%t,recording,%s,%s,%s,%s,%s⟩\nend %s\n", role.Image, names, limit, physical, frame, busy, name)
	}
	return b.String()
}
