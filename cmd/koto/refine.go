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
	"time"

	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/verify"
)

func refineSource(args []string) error {
	flags := flag.NewFlagSet("refine", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	output := flags.String("o", "", "standalone Lean certificate output")
	layout := flags.String("layout", "", "resource and per-entry exclusion ranges for issuer refinement")
	timeout := flags.Duration("timeout", 2*time.Minute, "proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Println("Usage: koto refine -o proof.lean iox|http2|websocket|quic|quic-varint-decode|quic-byte-field source.go")
			fmt.Println("       koto refine -o proof.lean websocket-text receiver.go [declarations.go ...]")
			fmt.Println("       koto refine -o proof.lean quic-vote|quic-vote-end vote_end.go vote.go")
			fmt.Println("       koto refine -o proof.lean urex stream_backend.go cqe_extended_unix.go cqe_flags_unix.go io_uring_linux.go [backend.go]")
			fmt.Println("       koto refine -layout ranges.json -o proof.lean issuer original.go [revised.go ...]")
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return err
	}
	if flags.NArg() < 2 || filepath.Ext(*output) != ".lean" || *timeout <= 0 {
		return fmt.Errorf("refine requires -o proof.lean, an operation family, its Go files and a positive timeout")
	}
	var inputs []refine.Source
	for _, path := range flags.Args()[1:] {
		if filepath.Ext(path) != ".go" {
			return fmt.Errorf("expected a Go source file, got %s", path)
		}
		src, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		inputs = append(inputs, refine.Source{Path: path, Data: src})
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	if flags.Arg(0) == "issuer" {
		if *layout == "" {
			return fmt.Errorf("issuer refinement requires -layout ranges.json")
		}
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
		paths := append([]string{*layout}, flags.Args()[1:]...)
		if err = writeArtifacts([]artifact{{*output, []byte(certificate)}}, paths...); err != nil {
			return err
		}
		_, err = os.Stdout.Write(report)
		return err
	}
	if *layout != "" {
		return fmt.Errorf("-layout applies to issuer refinement")
	}
	certificate, err := refine.Certificate(ctx, flags.Arg(0), inputs...)
	if err != nil {
		return err
	}
	if _, err := verify.Check(ctx, certificate); err != nil {
		return err
	}
	if err := writeArtifacts([]artifact{{*output, []byte(certificate)}}, flags.Args()[1:]...); err != nil {
		return err
	}
	fmt.Printf("checked %s against the %s contract\n", strings.Join(flags.Args()[1:], ", "), flags.Arg(0))
	return nil
}
