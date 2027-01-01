// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"context"
	"fmt"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

// A recurring schedule names operations. Each execution supplies its own bits.
type RecurringFIFOReport struct {
	Format       string          `json:"format"`
	Participants []Input         `json:"participants"`
	Minimum      int             `json:"minimum_uniform_capacity"`
	Turns        []Turn          `json:"turns"`
	Proof        verify.Evidence `json:"proof"`
}

func PrepareRecurringFIFO(path string) (RecurringFIFOReport, string, error) {
	var report RecurringFIFOReport
	net, roles, err := recurringQueues(path)
	if err != nil {
		return report, "", err
	}
	width, best, blocked, err := net.minimumFIFO()
	if err != nil {
		return report, "", err
	}
	report.Format = "koto/recurring-fifo/1"
	report.Minimum, report.Turns = width, net.bitSchedule(best)
	for i, r := range net.roles {
		report.Participants = append(report.Participants, Input{r.Name, r.Source, net.endpoints[i].hash})
	}
	return report, fifoCertificate(net, width, best, blocked, roles), nil
}

func PrepareRecurringPlacements(ctx context.Context, path string) (PlacementReport, string, error) {
	net, roles, err := recurringQueues(path)
	if err != nil {
		return PlacementReport{}, "", err
	}
	return net.placements(ctx, roles)
}

func (net network) bitSchedule(run fifoRun) []Turn {
	turns := make([]Turn, len(run.turns))
	for i, e := range run.turns {
		turns[i] = Turn{Actor: net.roles[e.actor].Name, Operation: e.operation, Peer: net.roles[e.peer].Name}
	}
	return turns
}

// Match the original messages on each directed route before erasing values.
// A receiver may consume only the oldest outstanding message from its sender.
func recurringQueues(path string) (network, []*lang.Role, error) {
	return recurringRoutes(path, true)
}

// An unbounded repetition requires every reachable turn to recur.
// Finite recordings also admit a terminal turn followed by local cleanup.
func recurringRoutes(path string, forever bool) (network, []*lang.Role, error) {
	net, roles, err := loadRecurring(path)
	if err != nil {
		return network{}, nil, err
	}
	sends := make(map[route][]int)
	for i, ep := range net.endpoints {
		for _, ins := range roles[i].Code {
			if forever && ins.Action.Kind == "close" {
				return network{}, nil, fmt.Errorf("recurring FIFO role %q can exit", net.roles[i].Name)
			}
		}
		for j, m := range ep.Session {
			if m.Send {
				r := route{i, ep.peers[j]}
				sends[r] = append(sends[r], j)
			}
		}
	}
	for i, ep := range net.endpoints {
		for j, m := range ep.Session {
			if m.Send {
				continue
			}
			from := ep.peers[j]
			r := route{from, i}
			queue := sends[r]
			if len(queue) == 0 || !roles[from].MatchesMessage(queue[0], roles[i], j) {
				return network{}, nil, fmt.Errorf("recurring messages disagree from %s to %s at receive %d", net.roles[from].Name, net.roles[i].Name, j+1)
			}
			sends[r] = queue[1:]
		}
	}
	for i := range net.endpoints {
		ep := &net.endpoints[i]
		word, peers := ep.Session, ep.peers
		ep.Session, ep.peers = nil, nil
		for j, m := range word {
			peer := peers[j]
			if m.Send && len(sends[route{i, peer}]) != 0 {
				return network{}, nil, fmt.Errorf("unmatched recurring send from %s to %s", net.roles[i].Name, net.roles[peer].Name)
			}
			for range roles[i].MessageWidth(j) {
				ep.Session = append(ep.Session, lang.SessionAction{Send: m.Send, Type: lang.Unit})
				ep.peers = append(ep.peers, peer)
			}
		}
		// One Unit per committed bit. Reaching the end of this finite
		// projection means reentry in the role, without a close or release.
		if !forever {
			continue
		}
		unit := lang.Value{Type: lang.Unit}
		ep.tree = &lang.Tree{Kind: "return", Value: unit}
		for _, step := range slices.Backward(ep.Session) {
			action := lang.Action{Kind: "recv", Payload: lang.Unit}
			if step.Send {
				action = lang.Action{Kind: "send", Value: unit}
			}
			ep.tree = &lang.Tree{Kind: "action", Action: action, Next: ep.tree}
		}
	}
	return net, roles, nil
}

func writeRecurringMembers(b *strings.Builder, net network, roles []*lang.Role) {
	b.WriteString("section\nopen Koto.Role\n")
	for i, role := range roles {
		role.WriteRoleFacts(b, i)
		fmt.Fprintf(b, "def player%[1]d : FIFO.Member := ⟨Member%[1]d.spec, Member%[1]d.code, Member%[1]d.entries, [", i)
		for j, peer := range net.endpoints[i].peers {
			if j > 0 {
				b.WriteString(", ")
			}
			fmt.Fprintf(b, "(%t, %d)", net.endpoints[i].Session[j].Send, peer)
		}
		b.WriteString("]⟩\n")
	}
	b.WriteString("end\n")
}

func writeRecurringNetwork(b *strings.Builder, net network, roles []*lang.Role) {
	writeRecurringMembers(b, net, roles)
	var members []string
	for i := range roles {
		fmt.Fprintf(b, "theorem admitted%[1]d : Role.FIFO.Checked player%[1]d := ⟨Member%[1]d.checked, by decide, rfl⟩\n", i)
		members = append(members, fmt.Sprintf("player%d", i))
	}
	fmt.Fprintf(b, "def initial : Vector Role.FIFO.Member %d := #v[%s]\n", len(roles), strings.Join(members, ", "))
	b.WriteString(`abbrev team (i : Fin initial.size) := initial[i]
abbrev startNetwork := (Role.FIFO.room (Role.FIFO.words team)).roles
abbrev endNetwork : Link.Network initial.size := fun _ => Role.FIFO.frame []
theorem checkedTeam : ∀ i, Role.FIFO.Checked (team i) :=
  `)
	for i := range roles {
		fmt.Fprintf(b, "Fin.cases admitted%d (", i)
	}
	b.WriteString("fun i => Fin.elim0 i" + strings.Repeat(")", len(roles)) + "\n#print axioms checkedTeam\n")
	b.WriteString(`theorem live {c : Capacity} {k : Nat} {w : List Turn}
    (exec : Role.FIFO.Executes c team k w) (i : Fin initial.size)
    (script : List Role.Live.Command)
    (input : (Role.Live.polls script).filter (·.commit) = (Role.FIFO.project i w).map Prod.fst) :
    Role.Network.Plays (team i).spec (team i).code (Role.FIFO.project i w) script ∧
      ((Role.Live.polls script).filter (·.commit)).length = k * (team i).slots.length :=
  ⟨Role.FIFO.live exec i (checkedTeam i) script input, Role.FIFO.committed_polls exec i script input⟩
#print axioms live
`)
}

func writeRepeatedPlan(b *strings.Builder, capacity, suffix string) {
	fmt.Fprintf(b, `theorem repeated%[1]s (k : Nat) :
    ∃ h, h.map Role.FIFO.erase = Role.FIFO.copies history%[1]s k ∧
      Role.FIFO.Executes %[2]s team k h :=
  Role.FIFO.repeat_run checkedTeam (Role.FIFO.of_path composed%[1]s returned rfl) k
#print axioms repeated%[1]s
`, suffix, capacity)
}
