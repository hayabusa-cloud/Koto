// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/verify"
)

func refineSource(args []string) error {
	flags := commandFlags("refine")
	output := flags.String("o", "", "standalone Lean certificate output")
	layout := flags.String("layout", "", "resource and per-entry exclusion ranges for issuer refinement")
	timeout := flags.Duration("timeout", defaultProofTimeout, "proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return printHelp(flags, refineUsage, "Check the selected Go operations and write a Lean certificate for the supplied sources.")
		}
		return err
	}
	if flags.NArg() < 2 || filepath.Ext(*output) != ".lean" || *timeout <= 0 {
		return fmt.Errorf("refine requires -o proof.lean, an operation family, its Go files and a positive timeout")
	}
	family, sources := flags.Arg(0), flags.Args()[1:]
	issuer := family == "issuer"
	if issuer && *layout == "" {
		return fmt.Errorf("issuer refinement requires -layout ranges.json")
	}
	if !issuer && *layout != "" {
		return fmt.Errorf("-layout applies to issuer refinement")
	}
	for _, path := range sources {
		if filepath.Ext(path) != ".go" {
			return fmt.Errorf("expected a Go source file, got %s", path)
		}
	}
	inputs := make([]refine.Source, len(sources))
	for i, path := range sources {
		src, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		inputs[i] = refine.Source{Path: path, Data: src}
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	if issuer {
		data, err := os.ReadFile(*layout)
		if err != nil {
			return err
		}
		certificate, err := refine.ExclusionCertificate(data, inputs)
		if err != nil {
			return err
		}
		report, err := verify.RenderExclusion(ctx, certificate)
		if err != nil {
			return err
		}
		paths := append([]string{namedInput(*layout)}, sources...)
		if err = writeArtifacts([]artifact{{*output, []byte(certificate)}}, paths...); err != nil {
			return err
		}
		_, err = os.Stdout.Write(report)
		return err
	}
	certificate, err := refine.Certificate(ctx, family, inputs...)
	if err != nil {
		return err
	}
	if _, err := verify.Check(ctx, certificate); err != nil {
		return err
	}
	if err := writeArtifacts([]artifact{{*output, []byte(certificate)}}, sources...); err != nil {
		return err
	}
	return reportf("checked %s against the %s contract\n", strings.Join(sources, ", "), family)
}
