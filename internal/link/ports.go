// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"os"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

type PortStep struct {
	Role     string  `json:"role"`
	Position int     `json:"position"`
	Action   string  `json:"action"`
	Peer     string  `json:"peer,omitempty"`
	Value    *uint32 `json:"rank,omitempty"`
	Token    int     `json:"token,omitempty"`
}

type PortReport struct {
	Format         string            `json:"format"`
	ManifestSHA256 string            `json:"manifest_sha256"`
	Sources        map[string]string `json:"sources"`
	Steps          []PortStep        `json:"schedule"`
	Returns        map[string]uint32 `json:"returns"`
	Calls          int               `json:"host_calls"`
	Limit          uint32            `json:"max_noncommitting"`
	Bound          uint64            `json:"attempt_bound"`
	Execution      *PortCut          `json:"execution,omitempty"`
	Proof          verify.Evidence   `json:"proof"`
}

type portRole struct {
	Role
	*lang.Protocol
	raw            []byte
	partners       []int
	address, index int
	values         []uint32
	// Slot names are fresh for the whole program. Retain their logical
	// identities for replay at earlier cuts. Ownership lives in the cursor.
	tokens map[string]int
}

func (r *portRole) peer() int {
	if r.index == len(r.partners) {
		return -1
	}
	return r.partners[r.index]
}

func (r *portRole) emit(report *PortReport, peer string, value *uint32, token int) {
	a := r.Code[r.address]
	report.Steps = append(report.Steps, PortStep{r.Role.Name, r.address, a.Key(), peer, value, token})
	if a.Op == "return" {
		report.Returns[r.Role.Name] = *value
	} else {
		report.Calls++
	}
	if peer != "" {
		r.index++
	}
	r.address++
}

// PreparePorts constructs a serial witness of rendezvous. With an explicit
// peer at every transfer, distinct enabled pairs share no endpoint.
func PreparePorts(path string, limit uint32) (PortReport, string, error) {
	return PreparePortCut(path, "", limit)
}

// PreparePortCut keeps the linked schedule and the optional observed prefix
// separate. A partial history cannot change the predicted final results.
func PreparePortCut(path, history string, limit uint32) (PortReport, string, error) {
	return preparePortCut(path, history, limit, nil)
}

func preparePortCut(path, history string, limit uint32, backend *Backend) (PortReport, string, error) {
	m, manifest, err := readManifest(path)
	report := PortReport{Format: "koto/ports/1", Sources: map[string]string{}, Returns: map[string]uint32{}, Limit: limit}
	if err != nil {
		return report, "", err
	}
	report.ManifestSHA256 = verify.Digest(manifest)
	ids := map[string]int{}
	for i, r := range m.Roles {
		if _, dup := ids[r.Name]; dup || strings.TrimSpace(r.Name) == "" {
			return report, "", fmt.Errorf("empty or duplicate participant %q", r.Name)
		}
		ids[r.Name] = i
	}
	rs := make([]portRole, len(m.Roles))
	next := 0
	for i, r := range m.Roles {
		file := relativeTo(path, r.Source)
		raw, err := os.ReadFile(file)
		if err != nil {
			return report, "", err
		}
		p, err := lang.ReadProtocol(file, raw)
		if err != nil {
			return report, "", err
		}
		if p == nil {
			return report, "", fmt.Errorf("%s: expected a protocol", file)
		}
		count := 0
		for _, a := range p.Code {
			switch a.Op {
			case "send", "recv", "delegate", "accept":
				count++
			}
		}
		if count != len(r.Peers) {
			return report, "", fmt.Errorf("%s requires %d peers", r.Name, count)
		}
		// Resolve the declarations before scheduling. Deriving this list from
		// the schedule would let equally typed partners trade places.
		row := make([]int, len(r.Peers))
		for k, name := range r.Peers {
			if name == nil {
				return report, "", fmt.Errorf("%s: name each protocol peer", r.Name)
			}
			id, ok := ids[*name]
			if !ok || id == i {
				return report, "", fmt.Errorf("%s: invalid peer %q", r.Name, *name)
			}
			row[k] = id
		}
		report.Sources[r.Name] = verify.Digest(raw)
		rs[i] = portRole{Role: r, Protocol: p, raw: raw, partners: row, tokens: map[string]int{}}
		for _, s := range p.Inputs {
			next++
			rs[i].tokens[s.Name] = next
		}
	}
	var plan, messages, tickets []string
	remaining := len(rs)
	for remaining > 0 {
		advanced := false
		for i := range rs {
			r := &rs[i]
			if r.address == len(r.Code) {
				continue
			}
			a := r.Code[r.address]
			var value *uint32
			if a.Value != nil {
				x := a.Value.Eval(r.values)
				value = &x
			}
			switch a.Op {
			case "recv", "accept":
				continue
			case "send", "delegate":
				j := r.peer()
				s := &rs[j]
				if s.address == len(s.Code) || s.peer() != i {
					continue
				}
				b := s.Code[s.address]
				if b.Op != "recv" && b.Op != "accept" {
					continue
				}
				sent, received := r.tokens[a.Slot.Name], s.tokens[b.Slot.Name]
				if a.Op == "send" && b.Op == "recv" && a.Size == b.Size && r.Schema(a.Type) == s.Schema(b.Type) {
					s.values = append(s.values, *value)
				} else if a.Op == "delegate" && b.Op == "accept" && a.Slot.Kind == b.Slot.Kind {
					received = sent
					s.tokens[b.Slot.Name] = sent
				} else {
					return report, "", fmt.Errorf("%s.%s and %s.%s disagree on protocol", r.Role.Name, a.Key(), s.Role.Name, b.Key())
				}
				plan = append(plan, fmt.Sprintf("(.exchange %d %d %s %s)", i, j, r.LeanOp(a), s.LeanOp(b)))
				msg := "none"
				if value != nil {
					msg = fmt.Sprintf("(some %d)", *value)
				}
				messages = append(messages, msg)
				tickets = append(tickets, fmt.Sprintf("(%d,%d)", sent, received))
				r.emit(&report, s.Role.Name, value, sent)
				s.emit(&report, r.Role.Name, value, received)
			default:
				if a.Op == "acquire" {
					next++
					r.tokens[a.Slot.Name] = next
				}
				if a.Op == "return" {
					remaining--
				}
				plan = append(plan, fmt.Sprintf("(.localStep %d %s)", i, r.LeanOp(a)))
				messages = append(messages, "none")
				tickets = append(tickets, fmt.Sprintf("(%d,0)", r.tokens[a.Slot.Name]))
				r.emit(&report, "", value, r.tokens[a.Slot.Name])
			}
			advanced = true
		}
		if !advanced {
			return report, "", fmt.Errorf("protocol rendezvous blocked: unmatched transfer or cycle")
		}
	}
	report.Bound = uint64(report.Calls) * (uint64(limit) + 1)
	var proof strings.Builder
	portCertificate(&proof, manifest, rs, plan, messages, tickets, report)
	if backend != nil {
		if err := backend.emit(&proof, rs, path); err != nil {
			return report, "", err
		}
	} else if history == "" {
		proof.WriteString("def main := Manifest.replay manifestBytes files declared\n")
	} else {
		report.Execution, err = checkPortCut(&proof, history, rs, ids, report)
		if err != nil {
			return report, "", err
		}
	}
	return report, proof.String(), nil
}

func portCertificate(b *strings.Builder, manifest []byte, rs []portRole, plan, messages, tickets []string, report PortReport) {
	b.WriteString(lang.PortHeader)
	b.WriteString("def manifestBytes : ByteArray := ")
	lang.WriteSourceBytes(b, string(manifest))
	b.WriteByte('\n')
	var ports, declared, files []string
	sources := make(map[string]string)
	for i, r := range rs {
		fmt.Fprintf(b, "namespace Role%d\n", i)
		r.WriteLeanEndpoint(b)
		fmt.Fprintf(b, "end Role%d\n", i)
		ports = append(ports, fmt.Sprintf("Role%d.endpoint", i))
		declared = append(declared, natList(r.partners))
		// One byte witness suffices when several roles share a program.
		source, known := sources[string(r.raw)]
		if !known {
			source = fmt.Sprintf("source%d", i)
			sources[string(r.raw)] = source
			fmt.Fprintf(b, "def %s : ByteArray := ", source)
			lang.WriteSourceBytes(b, string(r.raw))
			b.WriteByte('\n')
		}
		var input strings.Builder
		input.WriteString("⟨")
		lang.WriteLeanString(&input, r.Role.Name)
		input.WriteString(", ")
		lang.WriteLeanString(&input, r.Role.Source)
		fmt.Fprintf(&input, ", %s⟩", source)
		files = append(files, input.String())
	}
	fmt.Fprintf(b, "def files : List Manifest.Input := [%s]\ndef declared : List (List Nat) := [%s]\n", strings.Join(files, ",\n"), strings.Join(declared, ","))
	fmt.Fprintf(b, "def ports : List Interface := [%s]\ndef plan : List Beat := [%s]\ndef messages : List (Option Nat) := [%s]\n", strings.Join(ports, ",\n"), strings.Join(plan, ",\n"), strings.Join(messages, ","))
	b.WriteString("theorem compatible : linked ports plan = true := by decide\n#print axioms compatible\n")
	for i, r := range rs {
		if r.HasChoices() {
			fmt.Fprintf(b, `namespace Role%[1]d
theorem projectedMeaning {l es d op ops w} (h : run l (start endpoint) es = some d)
    (atOp : d.rest = op :: ops) (uses : Choice.output op = some w) :
    ∃ past term, project %[1]d plan = past ++ op :: ops ∧
      terms[past.length]? = some (some term) ∧ term.eval d.data = some (w.eval d.data) :=
  Choice.projected compatible (by decide) lowering h atOp uses
#print axioms projectedMeaning
end Role%[1]d
`, i)
		}
	}
	b.WriteString(`theorem wired : routes ports.length plan = declared := by decide
#print axioms wired
theorem partners {past rest : List Beat} {i j : Nat} {a b : Op}
    (h : plan = past ++ .exchange i j a b :: rest) :
    nextPeer declared i past = some j ∧ nextPeer declared j past = some i :=
  peers_at_exchange (ps := ports) (rest := rest) (a := a) (b := b) (h ▸ compatible) (h ▸ wired)
#print axioms partners
`)
	fmt.Fprintf(b, "def tickets : List (Nat × Nat) := [%s]\n", strings.Join(tickets, ","))
	b.WriteString("theorem discharged : settled ports plan tickets = true := by decide\n#print axioms discharged\n")
	b.WriteString(`theorem orderedTransfers : Cut.orderedPaths ports plan tickets = true := by decide
#print axioms orderedTransfers
theorem exclusive {xs : List Nat} (valid : Cut.closed (Cut.graph plan) xs)
    {t : Nat} (issued : t ∈ Cut.issued ports plan) :
    (Cut.locations ports plan tickets xs t).length ≤ 1 :=
  Cut.exclusive_at_cut orderedTransfers valid issued
#print axioms exclusive
`)
	b.WriteString("theorem ownership {l r : List Beat} (h : plan = l ++ r) : ∃ mid tags, account (inventory ports) l = some (mid,tags) ∧ mid.unique := unique_prefix (tokens := tickets) (ys := r) (h ▸ discharged)\n#print axioms ownership\n")
	fmt.Fprintf(b, "theorem bound : charge (credits %d plan) = %d := by decide\n#print axioms bound\n", report.Limit, report.Bound)
	fmt.Fprintf(b, "theorem composed : (ports.map (fun p => remaining (erase (start p)))).sum = %d ∧ (plan.map Beat.calls).sum = %d := by decide\n#print axioms composed\n", report.Calls, report.Calls)
	for i, r := range rs {
		fmt.Fprintf(b, "theorem participant%d : outcome ports plan messages %d = some %d := by decide\n#print axioms participant%d\n", i, i, report.Returns[r.Role.Name], i)
	}
}
