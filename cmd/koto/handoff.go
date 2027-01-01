// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func handoff(args []string) error {
	flags := flag.NewFlagSet("handoff", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	proof := flags.String("proof", "", "save the independently replayable Lean certificate")
	monitor := flags.String("monitor", "", "save the Go monitor for traffic.reports")
	timeout := flags.Duration("timeout", defaultProofTimeout, "proof and finite search timeout")
	const usage = "koto handoff [-proof path.lean] [-monitor path.go] [-timeout duration] handoff.json"
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return printHelp(flags,
				"Usage: "+usage,
				"Find the smallest wire range for the retained views, or show two conflicting turns.",
				"List earlier replies that may still arrive in pending, each with its turn and original symbol.",
				"Or use traffic to derive them from ordered sends and retirement reports.",
				"Declare traffic.reports to keep tracking old replies after the cut.",
				"Use traffic.additional_reports to compile a checked change of reports.",
			)
		}
		return err
	}
	path := flags.Arg(0)
	if flags.NArg() != 1 || path == "-" || *timeout <= 0 || (*proof != "" && filepath.Ext(*proof) != ".lean") || (*monitor != "" && filepath.Ext(*monitor) != ".go") {
		return fmt.Errorf("usage: %s (timeout must be positive)", usage)
	}
	if *monitor != "" {
		if err := checkTargetName(*monitor); err != nil {
			return err
		}
		if err := checkProjectionOutput(*monitor, false); err != nil {
			return err
		}
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	certificate, inputs, err := trace.Handoff(ctx, path, data)
	if err != nil {
		return err
	}
	plan, evidence, err := verify.RenderHandoff(ctx, certificate, path)
	if err != nil {
		return err
	}
	var files []artifact
	if *proof != "" {
		files = append(files, artifact{*proof, []byte(certificate)})
	}
	// Lean renders the source from the checked schedule. Keep the plan
	// independent of the requested output paths.
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(plan, &fields); err != nil {
		return err
	}
	var digest string
	var total json.RawMessage
	if data, ok := fields["monitor_go"]; ok {
		var source string
		if err := json.Unmarshal(data, &source); err != nil {
			return err
		}
		digest = verify.Digest([]byte(source))
		if *monitor != "" {
			files = append(files, artifact{*monitor, []byte(source)})
		}
		delete(fields, "monitor_go")
		// Keep an undecided change (null) distinct from a negative proof.
		total = fields["extension_total"]
		delete(fields, "extension_total")
		plan, err = json.Marshal(fields)
		if err != nil {
			return err
		}
	} else if *monitor != "" {
		return fmt.Errorf("-monitor requires traffic.reports")
	}
	if err := writeManifestArtifacts(files, inputs); err != nil {
		return err
	}
	return writeJSON(struct {
		Format   string          `json:"format"`
		Manifest string          `json:"manifest_sha256"`
		Monitor  string          `json:"monitor_sha256,omitempty"`
		Total    json.RawMessage `json:"extension_total,omitempty"`
		Plan     json.RawMessage `json:"plan"`
		Proof    verify.Evidence `json:"proof"`
	}{"koto/handoff-result/1", verify.Digest(data), digest, total, plan, evidence})
}
