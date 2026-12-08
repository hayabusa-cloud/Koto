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
	"time"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func linkEndpoints(args []string) error {
	flags := flag.NewFlagSet("link", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	proof := flags.Bool("emit-lean", false, "print the checked Lean certificate instead of the JSON result")
	calls := flags.String("calls", "", "check completed host poll histories against a linked rendezvous execution")
	fifo := flags.Bool("fifo", false, "derive the least uniform FIFO capacity for a complete execution")
	placements := flags.Bool("placements", false, "derive every minimal allocation of directed FIFO slots")
	resize := flags.String("resize", "", "derive safe FIFO widths at a cut, with optional progress thresholds for one layout or every width")
	replace := flags.String("replace", "", "check a role change at a FIFO cut using the named sender reports")
	timeout := flags.Duration("timeout", 2*time.Minute, "proof-checking timeout")
	if err := flags.Parse(args); err != nil {
		if !errors.Is(err, flag.ErrHelp) {
			return err
		}
		fmt.Println("Usage: koto link [flags] network.json")
		flags.SetOutput(os.Stdout)
		flags.PrintDefaults()
		return nil
	}
	if flags.NArg() != 1 || *timeout <= 0 {
		return fmt.Errorf("link requires one network manifest and a positive timeout")
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	if *replace != "" {
		if *calls != "" || *fifo || *placements || *resize != "" {
			return fmt.Errorf("-replace requires its own link invocation")
		}
		certificate, err := link.PrepareRoleChange(flags.Arg(0), *replace)
		if err != nil {
			return err
		}
		result, evidence, err := verify.RenderRoleChange(ctx, certificate, flags.Arg(0), *replace)
		if err != nil {
			return err
		}
		if *proof {
			_, err = fmt.Fprint(os.Stdout, certificate)
			return err
		}
		return writeJSON(struct {
			Decision json.RawMessage `json:"decision"`
			Proof    verify.Evidence `json:"proof"`
		}{result, evidence})
	}
	if *calls != "" {
		if *fifo || *placements || *resize != "" {
			return fmt.Errorf("-calls checks synchronous rendezvous and requires its own link invocation")
		}
		certificate, err := link.PrepareCalls(flags.Arg(0))
		if err != nil {
			return err
		}
		raw, err := os.ReadFile(*calls)
		if err != nil {
			return err
		}
		if len(raw) == 0 {
			return fmt.Errorf("%s: empty call history", *calls)
		}
		checked, err := verify.CheckImage(ctx, certificate, raw)
		if err != nil {
			return err
		}
		if *proof {
			_, err = fmt.Fprint(os.Stdout, certificate)
			return err
		}
		return writeJSON(struct {
			Format      string          `json:"format"`
			CallsSHA256 string          `json:"calls_sha256"`
			Proof       verify.Evidence `json:"proof"`
		}{"koto/checked-calls/1", verify.Digest(raw), checked})
	}
	if *resize != "" {
		if *fifo || *placements {
			return fmt.Errorf("-resize selects a live cut and cannot be combined with -fifo or -placements")
		}
		report, certificate, err := link.PrepareResize(ctx, flags.Arg(0), *resize)
		if err != nil {
			return err
		}
		return printLink(ctx, certificate, &report, &report.Proof, *proof)
	}
	if *placements {
		report, certificate, err := link.PreparePlacements(ctx, flags.Arg(0))
		if err != nil {
			return err
		}
		return printLink(ctx, certificate, &report, &report.Proof, *proof)
	}
	if *fifo {
		report, certificate, err := link.PrepareFIFO(flags.Arg(0))
		if err != nil {
			return err
		}
		return printLink(ctx, certificate, &report, &report.Proof, *proof)
	}
	report, certificate, err := link.Prepare(flags.Arg(0))
	if err != nil {
		return err
	}
	return printLink(ctx, certificate, &report, &report.Proof, *proof)
}

func printLink(ctx context.Context, certificate string, report any, evidence *verify.Evidence, emitLean bool) error {
	checked, err := verify.Check(ctx, certificate)
	if err != nil {
		return err
	}
	if emitLean {
		_, err = fmt.Fprint(os.Stdout, certificate)
		return err
	}
	*evidence = checked
	return writeJSON(report)
}
