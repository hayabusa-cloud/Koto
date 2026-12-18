// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"slices"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

const roleAssumption = "parser, nominal type checking and Boolean normalization correspond to the authored role"

func roleChecks() []string {
	return []string{"normalized session word and slot typing on every arm", "start and successor invariants", "same offers for every finite poll prefix in the checked model"}
}

func checkRole(ctx context.Context, path string, data []byte, role *lang.Role, image []byte, jsonOutput bool) error {
	proof, err := verify.CheckImage(ctx, role.Certificate(role.Code, role.Image, false), image)
	if err != nil {
		return err
	}
	if !jsonOutput {
		fmt.Printf("checked %s: role %s, %d reachable entries, %d instructions, %d wire actions per turn\n",
			path, role.Name, role.EntryCount(), len(role.Code), role.WireActions())
		return nil
	}
	var required []string
	for _, a := range role.Program.Actions {
		key := role.Program.BindingKey(a)
		if !slices.Contains(required, key) {
			required = append(required, key)
		}
	}
	return writeJSON(map[string]any{
		"format": "koto/check-role/1", "source": path, "source_sha256": verify.Digest(data),
		"role": role.Name, "graph_nodes": len(role.Code), "reachable_entries": role.EntryCount(),
		"wire_actions_per_turn": role.WireActions(), "retained_resources": role.Program.Resources,
		"wire_fields":       role.WireFields(),
		"required_bindings": required, "proof": proof, "checked": roleChecks(),
		"assumptions": []string{roleAssumption, "host owns scheduling, custody and settlement"},
	})
}

func reportPortCheck(path string, input []byte, p *lang.Protocol, proof verify.Evidence) error {
	checked := []string{"normalized ordinal bounds and linear residual", "direct execution and conditional polling bound in the checked model"}
	if p.HasChoices() {
		checked = append(checked, "least jointly permitted answers at each use of a local decision")
	}
	return writeJSON(map[string]any{
		"format": "koto/protocol/1", "source": path, "source_sha256": verify.Digest(input),
		"interface": p, "actions": len(p.Code) - 1, "result_type": p.Code[len(p.Code)-1].Type,
		"required_bindings": slices.Sorted(maps.Keys(p.RequiredBindings())),
		"residual":          lang.Residual{}, "proof": proof,
		"checked":     checked,
		"assumptions": []string{"source and schema elaboration, normalized encoding", "host owns scheduling, custody and settlement"},
	})
}

func reportCheck(path string, source []byte, p lang.Program, residual lang.Residual, proof verify.Evidence) error {
	requirements := make([]string, 0)
	for _, action := range p.Actions {
		key := p.BindingKey(action)
		if !slices.Contains(requirements, key) {
			requirements = append(requirements, key)
		}
	}
	return writeJSON(struct {
		Format       string          `json:"format"`
		Source       string          `json:"source"`
		SourceSHA256 string          `json:"source_sha256"`
		Actions      int             `json:"actions"`
		Result       lang.Value      `json:"result"`
		Requirements []string        `json:"required_bindings"`
		Residual     lang.Residual   `json:"residual"`
		Proof        verify.Evidence `json:"proof"`
		Checked      []string        `json:"checked"`
		Assumptions  []string        `json:"assumptions"`
	}{
		Format: "koto/check/1", Source: path, SourceSHA256: verify.Digest(source),
		Actions: len(p.Actions), Result: p.Result, Requirements: requirements,
		Residual: residual, Proof: proof,
		Checked:     []string{"source typing and exact residual obligations in F_seq", "canonical flat lowering in the checked model", "conditional polling bound in the checked model"},
		Assumptions: []string{"source parser and Lean encoding correspondence", "no concrete host, physical execution, timing, or cost claim"},
	})
}

func reportBranchCheck(path string, source []byte, e lang.Endpoint, out lang.BranchResult, graph []lang.Instruction, proof verify.Evidence) error {
	requirements := []string{}
	for _, instruction := range graph {
		if instruction.Kind != "return" {
			key := e.BindingKey(instruction.Action)
			if !slices.Contains(requirements, key) {
				requirements = append(requirements, key)
			}
		}
	}
	checked := []string{"all-arm source typing and uniform residuals", "checked surface specialization", "control graph correspondence", "same-reply surface execution and exact returned values", "abstract machine preservation and returned type/residual", "conditional polling bound by maximum path length"}
	if e.Image != nil {
		checked = append(checked, "all supplied graph addresses reachable", "independent Lean replay of the IR input")
	}
	return writeJSON(struct {
		Format       string          `json:"format"`
		Fragment     string          `json:"fragment"`
		Source       string          `json:"source"`
		SourceSHA256 string          `json:"source_sha256"`
		GraphNodes   int             `json:"graph_nodes"`
		ResultType   lang.Type       `json:"result_type"`
		Requirements []string        `json:"required_bindings"`
		Residual     lang.Residual   `json:"residual"`
		Proof        verify.Evidence `json:"proof"`
		Checked      []string        `json:"checked"`
		Assumptions  []string        `json:"assumptions"`
	}{
		Format: "koto/check/2", Fragment: "F_branch", Source: path, SourceSHA256: verify.Digest(source),
		GraphNodes: len(graph), ResultType: out.Type, Requirements: requirements, Residual: out.Residual, Proof: proof,
		Checked:     checked,
		Assumptions: []string{"source parser and direct surface encoding correspondence", "no concrete host, physical execution, timing, or cost claim"},
	})
}

func writeJSON(value any) error {
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	return encoder.Encode(value)
}
