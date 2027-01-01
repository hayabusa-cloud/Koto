// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"os"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

// RecurringReport describes a prefix and one nonempty period of complete
// rounds. Each round lists the individual rendezvous in commitment order.
type RecurringReport struct {
	Format    string          `json:"format"`
	Roles     []string        `json:"roles"`
	Sources   []string        `json:"source_sha256"`
	Prefix    [][]Message     `json:"prefix"`
	Period    [][]Message     `json:"period"`
	Positions []int           `json:"cycle_entry"`
	Proof     verify.Evidence `json:"proof"`
}

type exchange struct{ from, to int }

// Match whole messages first. Local wire order is independent of the bit
// values, so the same schedule works at every complete round boundary.
func recurringOrder(net network, roles []*lang.Role) ([]exchange, error) {
	at := make([]int, len(roles))
	left := 0
	for _, ep := range net.endpoints {
		left += len(ep.peers)
	}
	var order []exchange
	for left > 0 {
		previous := left
		for i, ep := range net.endpoints {
			if at[i] == len(ep.peers) || !ep.Session[at[i]].Send {
				continue
			}
			j := ep.peers[at[i]]
			dst := net.endpoints[j]
			if at[j] == len(dst.peers) || dst.peers[at[j]] != i || dst.Session[at[j]].Send {
				continue
			}
			if !roles[i].MatchesMessage(at[i], roles[j], at[j]) {
				return nil, fmt.Errorf("recurring messages disagree between %s and %s", net.roles[i].Name, net.roles[j].Name)
			}
			for range roles[i].MessageWidth(at[i]) {
				order = append(order, exchange{i, j})
			}
			at[i]++
			at[j]++
			left -= 2
		}
		if previous == left {
			return nil, fmt.Errorf("recurring session words cannot rendezvous at message offsets %v", at)
		}
	}
	return order, nil
}

func loadRecurring(path string) (network, []*lang.Role, error) {
	m, raw, err := readManifest(path)
	if err != nil {
		return network{}, nil, err
	}
	roles := make([]*lang.Role, len(m.Roles))
	net, err := bindPeers(m, raw, func(i int, decl Role) (endpoint, error) {
		file := relativeTo(path, decl.Source)
		data, err := os.ReadFile(file)
		if err != nil {
			return endpoint{}, err
		}
		role, err := lang.ReadRole(file, data)
		if err != nil {
			return endpoint{}, err
		}
		if role == nil {
			return endpoint{}, fmt.Errorf("-repeat requires recurring roles, found %s", file)
		}
		roles[i] = role
		var ep endpoint
		ep.hash = verify.Digest(data)
		ep.Session = role.Word()
		return ep, nil
	})
	return net, roles, err
}

func PrepareRecurring(path string) (RecurringReport, string, error) {
	var report RecurringReport
	net, roles, err := loadRecurring(path)
	if err != nil {
		return report, "", err
	}
	for i, r := range net.roles {
		report.Roles = append(report.Roles, r.Name)
		report.Sources = append(report.Sources, net.endpoints[i].hash)
	}
	order, err := recurringOrder(net, roles)
	if err != nil {
		return report, "", err
	}
	seen := make(map[string]int)
	var rounds [][]Message
	pc := make([]int, len(roles))
	for {
		key := fmt.Sprint(pc)
		if start, ok := seen[key]; ok {
			report.Format = "koto/recurring-link/1"
			report.Prefix, report.Period = rounds[:start], rounds[start:]
			report.Positions = slices.Clone(pc)
			return report, recurringProof(net, roles, order, report), nil
		}
		if (len(rounds)+1)*len(order) > lang.MaxBranchNodes {
			return report, "", fmt.Errorf("no repeating joint state within %d transfers", lang.MaxBranchNodes)
		}
		seen[key] = len(rounds)
		var messages []Message
		for _, x := range order {
			send, recv := roles[x.from].Code[pc[x.from]], roles[x.to].Code[pc[x.to]]
			if send.Action.Kind != "send" || recv.Kind != "receive" {
				return report, "", fmt.Errorf("a role exits before recurring round %d can complete", len(rounds)+1)
			}
			pc[x.from], pc[x.to] = send.Next, recv.No
			if send.Action.Value.Bool {
				pc[x.to] = recv.Next
			}
			messages = append(messages, Message{report.Roles[x.from], report.Roles[x.to], send.Action.Value})
		}
		rounds = append(rounds, messages)
	}
}

func recurringProof(net network, roles []*lang.Role, order []exchange, report RecurringReport) string {
	var b strings.Builder
	b.WriteString("import Proof.RoleNetwork\nimport Proof.RoleContract\nimport Proof.RoleMinimum\nopen Koto.Role\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n")
	for i, r := range roles {
		r.WriteRoleFacts(&b, i)
	}
	b.WriteString("open Koto.Role.Network\ndef members : List Member := [")
	for i, ep := range net.endpoints {
		if i != 0 {
			b.WriteString(",\n")
		}
		fmt.Fprintf(&b, "⟨Member%d.code, [", i)
		sep := ""
		for j, peer := range ep.peers {
			for range roles[i].MessageWidth(j) {
				fmt.Fprintf(&b, "%s(%t, %d)", sep, ep.Session[j].Send, peer)
				sep = ", "
			}
		}
		b.WriteString("]⟩")
	}
	b.WriteString("]\ndef entry : Positions := [")
	for i, addr := range report.Positions {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprint(&b, addr)
	}
	b.WriteString("]\n")
	writeRounds := func(name string, rounds [][]Message) {
		fmt.Fprintf(&b, "def %s : List Round := [", name)
		for i, round := range rounds {
			if i != 0 {
				b.WriteString(",\n")
			}
			b.WriteByte('[')
			for j, m := range round {
				if j != 0 {
					b.WriteString(", ")
				}
				fmt.Fprintf(&b, ".wire %d %d (.bool %t)", order[j].from, order[j].to, m.Value.Bool)
			}
			b.WriteByte(']')
		}
		b.WriteString("]\n")
	}
	writeRounds("lead", report.Prefix)
	writeRounds("period", report.Period)
	b.WriteString(`theorem scheduled : Network.check members lead period entry = true := by decide +kernel
theorem repeated (n : Nat) :
    period ≠ [] ∧ execute members (initial members) (lead ++ repeatRounds period n) = some entry :=
  recurring scheduled n
#print axioms scheduled
#print axioms repeated
`)
	for i := range roles {
		fmt.Fprintf(&b, `theorem Member%[1]d.live (n : Nat) (script : List Live.Command)
    (input : (Live.polls script).filter (·.commit) =
      (Network.project %[1]d (lead ++ repeatRounds period n)).map Prod.fst) :
    Plays Member%[1]d.spec Member%[1]d.code (Network.project %[1]d (lead ++ repeatRounds period n)) script :=
  Network.live scheduled (i := %[1]d) (by rfl) Member%[1]d.checked n script input
#print axioms Member%[1]d.live
`, i)
	}
	return b.String()
}
