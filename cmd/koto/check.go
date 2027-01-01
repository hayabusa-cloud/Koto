// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

const roleAssumption = "parser, nominal type checking and Boolean normalization correspond to the authored role"

const goBlockNotice = "Go block parsed only. Use koto compile or koto check -target to check the host package."

// A session at end still belongs to the caller. Only close consumes it.
func residualSummary(r lang.Residual) string {
	var b strings.Builder
	if len(r.Resources) == 0 {
		b.WriteString("no resources, ")
	}
	for _, resource := range r.Resources {
		fmt.Fprintf(&b, "%s %s, ", resource.Kind, resource.Name)
	}
	b.WriteString("session ")
	if !r.HasSession {
		b.WriteString("none")
		return b.String()
	}
	for _, action := range r.Session {
		if action.Send {
			b.WriteByte('!')
		} else {
			b.WriteByte('?')
		}
		b.WriteString(string(action.Type))
		b.WriteByte('.')
	}
	b.WriteString("end")
	return b.String()
}

func checkAssumptions(block *lang.GoBlock, claims ...string) []string {
	if block != nil {
		return append(claims, goBlockNotice)
	}
	return claims
}

func hostNotice(block *lang.GoBlock) string {
	if block != nil {
		return goBlockNotice + "\n"
	}
	return ""
}

func roleChecks(role *lang.Role) []string {
	checks := []string{"normalized session word and slot typing on every arm", "start and successor invariants", "same offers for every finite poll prefix in the checked model"}
	if role.Contract != nil {
		checks = append(checks, "service contract on every state and input, lifted to the checked graph")
	}
	if role.Reference() != nil {
		checks = append(checks, "reference service laws on the checked graph from the same initial state")
	}
	if len(role.Reductions()) != 0 {
		checks = append(checks, "pure reductions agree at every argument")
	}
	return checks
}

func proofEntry(role *lang.Role) verify.Entry {
	if role != nil && role.Reference() != nil {
		return verify.Revision
	}
	return verify.Main
}

func checkRole(ctx context.Context, path string, data []byte, role *lang.Role, image []byte, jsonOutput bool, against string) error {
	required := role.Reference()
	certificate := role.Certificate(role.Code, role.Image, false)
	proof, err := proofEntry(role).CheckImage(ctx, certificate, image)
	if err != nil {
		return err
	}
	if !jsonOutput {
		out := bufio.NewWriter(os.Stdout)
		fmt.Fprintf(out, "checked %s: role %s, %d reachable entries, %d instructions, %d wire actions per turn\nmaximum consecutive internal reductions = %d\n",
			path, role.Name, role.EntryCount(), len(role.Code), role.WireActions(), role.MaxSilent)
		if c := role.Contract; c != nil {
			for _, law := range c.Laws {
				fmt.Fprintf(out, "law %s: all %d state/input pairs\n", law, c.Cases)
			}
		}
		if required != nil {
			fmt.Fprintf(out, "satisfies %s: %d laws from the same initial state\n", against, len(required.Contract.Laws))
		}
		for _, result := range role.Reductions() {
			fmt.Fprintln(out, result)
		}
		fmt.Fprint(out, hostNotice(role.Program.GoHost))
		return out.Flush()
	}
	bindings := role.Program.RequiredBindings(role.Code)
	report := map[string]any{
		"format": "koto/check-role/1", "source": path, "source_sha256": verify.Digest(data),
		"role": role.Name, "graph_nodes": len(role.Code), "reachable_entries": role.EntryCount(),
		"max_silent_steps":      role.MaxSilent,
		"wire_actions_per_turn": role.WireActions(), "retained_resources": role.Program.Resources,
		"wire_fields":       role.WireFields(),
		"required_bindings": bindings, "go_signatures": gogen.EndpointABI.Signatures(bindings),
		"proof": proof, "checked": roleChecks(role),
		"assumptions": checkAssumptions(role.Program.GoHost, roleAssumption, "host owns scheduling, custody and settlement"),
	}
	if role.Contract != nil {
		report["service"] = role.Contract
	}
	if required != nil {
		report["against"] = map[string]any{"source": against, "source_sha256": verify.Digest([]byte(required.Source)), "service": required.Contract}
	}
	if values := role.Reductions(); len(values) != 0 {
		report["reductions"] = values
	}
	return writeJSON(report)
}

func reportPortCheck(path string, input []byte, p *lang.Protocol, proof verify.Evidence) error {
	required := slices.Sorted(maps.Keys(p.RequiredBindings()))
	checked := []string{"normalized ordinal bounds and linear residual", "direct execution and conditional polling bound in the checked model"}
	if p.HasChoices() {
		checked = append(checked, "least jointly permitted answers at each use of a local decision")
	}
	return writeJSON(map[string]any{
		"format": "koto/protocol/1", "source": path, "source_sha256": verify.Digest(input),
		"interface": p, "actions": len(p.Code) - 1, "result_type": p.Code[len(p.Code)-1].Type,
		"required_bindings": required, "go_signatures": gogen.ProtocolABI.Signatures(required),
		"residual": lang.Residual{}, "proof": proof,
		"checked":     checked,
		"assumptions": checkAssumptions(p.GoHost, "source and schema elaboration, normalized encoding", "host owns scheduling, custody and settlement"),
	})
}

func reportCheck(path string, source []byte, p lang.Program, residual lang.Residual, proof verify.Evidence) error {
	requirements := p.RequiredBindings(nil)
	return writeJSON(struct {
		Format       string            `json:"format"`
		Source       string            `json:"source"`
		SourceSHA256 string            `json:"source_sha256"`
		Actions      int               `json:"actions"`
		Result       lang.Value        `json:"result"`
		Requirements []string          `json:"required_bindings"`
		Signatures   map[string]string `json:"go_signatures"`
		Residual     lang.Residual     `json:"residual"`
		Proof        verify.Evidence   `json:"proof"`
		Checked      []string          `json:"checked"`
		Assumptions  []string          `json:"assumptions"`
	}{
		Format: "koto/check/1", Source: path, SourceSHA256: verify.Digest(source),
		Actions: len(p.Actions), Result: p.Result, Requirements: requirements,
		Signatures: gogen.EndpointABI.Signatures(requirements),
		Residual:   residual, Proof: proof,
		Checked:     []string{"source typing and exact residual obligations in F_seq", "canonical flat lowering in the checked model", "conditional polling bound in the checked model"},
		Assumptions: checkAssumptions(p.GoHost, "source parser and Lean encoding correspondence", "no concrete host, physical execution, timing, or cost claim"),
	})
}

const frameCheck = "return stack and static expansion agree for every machine prefix"

func appendLayoutChecks(checked []string, graph []lang.Instruction, image bool) []string {
	checked = append(checked, "all graph addresses reachable")
	if image {
		checked = append(checked, "independent Lean replay of the IR input")
	}
	behavioral := lang.DistinctRows(graph)
	if behavioral || lang.DistinctInstructions(graph) {
		checked = append(checked, "minimum instruction count and unique history-preserving address map from every covered layout of the same specialized program")
	}
	if behavioral {
		checked = append(checked, "minimum instruction count among finite endpoints with the same offers and returns",
			"reversing a successful address relocation before the next poll restores the original address")
	}
	return checked
}

func reportBranchCheck(path string, source []byte, e lang.Endpoint, out lang.BranchResult, graph []lang.Instruction, proof verify.Evidence) error {
	requirements := e.RequiredBindings(graph)
	checked := []string{"all-arm source typing and uniform residuals", "checked surface specialization", "control graph correspondence", "same-reply surface execution and exact returned values", "abstract machine preservation and returned type/residual", "conditional polling bound by maximum path length"}
	if e.Program.HasDelimitedControl() {
		checked = append(checked, frameCheck)
	}
	checked = appendLayoutChecks(checked, graph, e.Image != nil)
	return writeJSON(struct {
		Format       string            `json:"format"`
		Fragment     string            `json:"fragment"`
		Source       string            `json:"source"`
		SourceSHA256 string            `json:"source_sha256"`
		GraphNodes   int               `json:"graph_nodes"`
		ResultType   lang.Type         `json:"result_type"`
		Requirements []string          `json:"required_bindings"`
		Signatures   map[string]string `json:"go_signatures"`
		Residual     lang.Residual     `json:"residual"`
		Proof        verify.Evidence   `json:"proof"`
		Checked      []string          `json:"checked"`
		Assumptions  []string          `json:"assumptions"`
	}{
		Format: "koto/check/2", Fragment: "F_branch", Source: path, SourceSHA256: verify.Digest(source),
		GraphNodes: len(graph), ResultType: out.Type, Requirements: requirements, Residual: out.Residual, Proof: proof,
		Signatures:  gogen.EndpointABI.Signatures(requirements),
		Checked:     checked,
		Assumptions: checkAssumptions(e.GoHost, "source parser and direct surface encoding correspondence", "no concrete host, physical execution, timing, or cost claim"),
	})
}

func writeJSON(value any) error {
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	return encoder.Encode(value)
}
