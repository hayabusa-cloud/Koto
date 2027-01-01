// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

// Keep each existing entry point mandatory even if all its imports disappear.
// The Lean inventory discovers the supporting modules and new examples.
func checkProofExamples(root string) error {
	for _, name := range []string{
		"suspension", "entry", "borrowing", "relations", "families", "trampoline",
		"causal", "retirement", "environment", "indices", "utility-costs", "page-check",
		"service-check", "cut-check", "overlap-check", "moving-check", "convoy-check", "ebb-check",
		"ripple-check", "weir-check", "tack-check", "mast-check", "furl-check", "helm-check",
		"keel-check", "lookout-check", "prism-check", "mosaic-check", "pilot-check", "braid-check",
		"shuttle-check", "facet-check", "facet-run", "sounding-check", "sounding-limits", "sextant-check", "sextant-partial", "telltale-check", "weft-check", "loom-check", "grove-check", "ridge-check", "cairn-check", "belfry-check", "tern-check", "skiff-check",
		"pennon-check", "port-support", "optional-reports", "participation", "resize-equivalence", "exchange-support", "replanning",
	} {
		path := "examples/" + name + ".lean"
		if _, err := os.Stat(filepath.Join(root, path)); err != nil {
			return fmt.Errorf("required proof example %s: %w", path, err)
		}
	}
	return nil
}

func validateProofs(ctx context.Context, root string, env []string) error {
	if err := runCommand(ctx, root, env, os.Stdout, "lake", "build", "Proof.Audit"); err != nil {
		return err
	}
	var inventory bytes.Buffer
	if err := runCommand(ctx, root, env, &inventory, "lake", "env", "lean", "-DwarningAsError=true", "cmd/koto-validate/Inventory.lean"); err != nil {
		return fmt.Errorf("%w\n%s", err, inventory.Bytes())
	}
	var proofExamples []string
	if err := json.Unmarshal(inventory.Bytes(), &proofExamples); err != nil {
		return fmt.Errorf("read Lean example order: %w\n%s", err, inventory.Bytes())
	}
	if err := runExamples(ctx, root, env, "", proofExamples); err != nil {
		return err
	}
	// These witnesses need only the shipped files and the preceding modules.
	witnesses := []string{
		"branching/layout", "branching/echo.kir.proof", "branching/Named",
		"execution/RoleText", "execution/RoleGo", "execution/Retirement", "execution/Broadcast",
		"execution/Segments", "execution/handoff", "execution/ownership", "execution/referee-cut", "execution/retry",
		"execution/Pending", "execution/Migration", "execution/retry-policy", "execution/Observers",
		"gallery/Admission", "gallery/Placement", "gallery/Observers",
		"lobby/receipts", "lobby/rendezvous", "lobby/rounds",
		"lobby/testdata/views/Order", "lobby/testdata/views/Precedence", "lobby/testdata/views/Switch",
		"lobby/testdata/views/SignalCut",
		"lobby/referee/pending", "lobby/referee/withdrawal", "lobby/referee/routes", "lobby/referee/mixed",
		"penalty-kick/inequality", "penalty-kick/series/Memory", "penalty-kick/series/Turns",
		"ports/Conflict", "protocol/vote", "targets/Memory",
	}
	if err := runExamples(ctx, root, env, "", witnesses); err != nil {
		return err
	}
	_, err := fmt.Printf("PASS proofs: Proof.Audit and %d Lean examples\n", len(proofExamples)+len(witnesses))
	return err
}

// Full acceptance also supplies a generated history and optional lobby observations.
func validateExamples(ctx context.Context, root string, env []string, lobby string) error {
	return runExamples(ctx, root, env, lobby, []string{
		"execution/History", "execution/Checked", "execution/Residual",
		"lobby/referee/cycle", "lobby/referee/growing", "lobby/referee/resume",
	})
}

func runExamples(ctx context.Context, root string, env []string, lobby string, examples []string) error {
	for _, example := range examples {
		source := "examples/" + example + ".lean"
		args := []string{"env", "lean", "-DwarningAsError=true"}
		switch example {
		case "causal", "retirement", "facet-run":
			args = append(args, "--run")
		case "execution/RoleText", "execution/RoleGo", "execution/Retirement", "execution/History", "execution/Broadcast",
			"lobby/testdata/views/Order":
			args = append(args, "-o", ".lake/build/lib/lean/"+filepath.Base(example)+".olean")
		case "participation":
			args = append(args, "-o", ".lake/build/lib/lean/Participation.olean")
		case "branching/echo.kir.proof":
			args = append(args, "-o", ".lake/build/lib/lean/EchoCertificate.olean")
		default:
			if example[0] >= 'A' && example[0] <= 'Z' && !strings.Contains(example, "/") {
				args = append(args, "-R", "examples", "-o", ".lake/build/lib/lean/"+example+".olean")
			}
		}
		var evidence string
		switch example {
		case "lobby/referee/cycle":
			evidence = "cyclic-observations.txt"
		case "lobby/referee/growing", "lobby/referee/resume":
			evidence = filepath.Base(example) + "-observations.txt"
		}
		if example == "execution/History" {
			args = append(args, "--run", source, "examples/execution/round.koto", "examples/execution/independent.json")
		} else if lobby == "sess" && evidence != "" {
			args = append(args, "--run", source, filepath.Join(root, evidence))
		} else {
			args = append(args, source)
		}
		if err := runCommand(ctx, root, env, os.Stdout, "lake", args...); err != nil {
			return err
		}
	}
	return nil
}
