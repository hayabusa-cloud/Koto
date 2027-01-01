// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/verify"
)

func refineSource(args []string) error {
	flags := flag.NewFlagSet("refine", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	output := flags.String("o", "", "standalone Lean certificate output")
	layout := flags.String("layout", "", "resource and per-entry exclusion ranges for issuer refinement")
	timeout := flags.Duration("timeout", defaultProofTimeout, "proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return printHelp(flags,
				"Usage: koto refine -o proof.lean iox|http2|websocket|quic|quic-varint-decode|quic-byte-field source.go",
				"       koto refine -o proof.lean websocket-text receiver.go [declarations.go ...]",
				"       koto refine -o proof.lean quic-vote|quic-vote-end vote_end.go vote.go",
				"       koto refine -o proof.lean urex stream_backend.go cqe_extended_unix.go cqe_flags_unix.go io_uring_linux.go [backend.go]",
				"       koto refine -layout ranges.json -o proof.lean issuer original.go [revised.go ...]",
			)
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
