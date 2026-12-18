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
	"strings"
	"time"

	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func linkEndpoints(args []string) error {
	flags := flag.NewFlagSet("link", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	ports := flags.Bool("protocol", false, "compose protocol roles using the declared peers for data and ownership")
	role := flags.String("role", "", "with -protocol, compile a linked endpoint or native Go backend")
	provider := flags.String("transport", "", "native urex provider for -role (framed or stream)")
	pkg := flags.String("package", "", "with -transport, emit an importable Go package")
	out := flags.String("o", "", "file to write for -role (.go, .hpp, .cs, .ts, .wasm)")
	check := flags.Bool("check", false, "compare the target and its proof with fresh -role output")
	limit := flags.Uint64("max-noncommitting", 0, "per-action retry allowance for -protocol")
	proof := flags.Bool("emit-lean", false, "print the checked Lean certificate instead of the JSON result")
	discover := flags.String("discover", "", "check peer discovery under arrivals and departures for one communicating pair")
	applied := flags.String("applied", "", "check a handoff or rollout log and list the changes that preserve the peer")
	receipts := flags.Int("receipts", 0, "derive a minimum shared reply for a compatible rollout with at most this many grouped keys")
	followup := flags.Bool("followup", false, "with -receipts, retain one answer bit for later plans and count every withdrawal subset as a key")
	recurring := flags.Bool("repeat", false, "link recurring roles synchronously or with -fifo, -placements or -pool")
	pool := flags.String("pool", "", "derive optimal bit admissions from a shared slot budget, history and paused roles")
	local := flags.Bool("local", false, "emit the checked local admission plan for -pool")
	calls := flags.String("calls", "", "check host poll histories against the link (partial histories allowed with -protocol)")
	fifo := flags.Bool("fifo", false, "derive the least uniform FIFO capacity for a complete execution")
	placements := flags.Bool("placements", false, "derive every minimal allocation of directed FIFO slots")
	resize := flags.String("resize", "", "derive safe FIFO widths at a cut, with optional progress thresholds for one layout or every width")
	replace := flags.String("replace", "", "check a role change using named reports or derive its progress guard")
	timeout := flags.Duration("timeout", 2*time.Minute, "proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if !errors.Is(err, flag.ErrHelp) {
			return err
		}
		fmt.Println(`Usage: koto link [flags] network.json

Link one round by default. Use -repeat for recurring roles.
For either, -fifo finds the minimum uniform queue capacity and
-placements lists all minimal allocations by route. Run them separately.

Compile a linked endpoint with -protocol -role NAME -o endpoint.ts.
For a Go backend add -transport framed|stream -o main.go.
Select -package NAME to expose the worker and its owner to a service.

Flags:`)
		flags.SetOutput(os.Stdout)
		flags.PrintDefaults()
		return nil
	}
	if flags.NArg() != 1 || *timeout <= 0 {
		return fmt.Errorf("link requires one network manifest and a positive timeout")
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var compile, native, library, extra bool
	flags.Visit(func(f *flag.Flag) {
		switch f.Name {
		case "role", "o", "check":
			compile = true
		case "transport":
			compile, native = true, true
		case "package":
			compile, library = true, true
		case "protocol", "timeout":
		default:
			extra = true
		}
	})
	if compile {
		if extra || !*ports || *role == "" || *out == "" || strings.HasSuffix(*out, "_test.go") {
			return fmt.Errorf("expected -protocol -role NAME -o target with optional -check")
		}
		path, ext := flags.Arg(0), filepath.Ext(*out)
		var b link.Backend
		var err error
		if native {
			if *provider == "" || ext != ".go" || library && *pkg == "" {
				return fmt.Errorf("expected -transport framed|stream -o file.go with optional -package NAME")
			}
			b, err = link.PrepareService(path, *role, *provider, *pkg)
			if err == nil {
				_, err = verify.CheckBackend(ctx, b.Proof, path, b.Code)
			}
		} else {
			if library {
				return fmt.Errorf("-package requires -transport")
			}
			b, err = link.PrepareClient(path, *role)
			if err == nil {
				b.Code, err = verify.RenderClient(ctx, b.Proof, path, ext)
			}
		}
		if err != nil {
			return err
		}
		files := []artifact{{*out, b.Code}, {*out + ".proof.lean", []byte(b.Proof)}}
		if *check {
			return checkArtifacts(files)
		}
		return writeArtifacts(files, b.Inputs...)
	}
	if *ports {
		allowed := true
		flags.Visit(func(f *flag.Flag) {
			switch f.Name {
			case "protocol", "timeout", "emit-lean", "max-noncommitting":
			case "calls":
				allowed = allowed && *calls != ""
			default:
				allowed = false
			}
		})
		if !allowed || *limit > 1<<32-1 {
			return fmt.Errorf("-protocol expects an explicit peer manifest and at most a 32-bit retry allowance")
		}
		result, cert, err := link.PreparePortCut(flags.Arg(0), *calls, uint32(*limit))
		if err != nil {
			return err
		}
		if cut := result.Execution; cut != nil && cut.HasTransport {
			cut.Transport, result.Proof, err = verify.RenderTransport(ctx, cert, flags.Arg(0), *calls)
		} else {
			result.Proof, err = verify.CheckPortLink(ctx, cert, flags.Arg(0), *calls)
		}
		if err != nil {
			return err
		}
		return writeLink(cert, result, *proof)
	}
	if *limit != 0 {
		return fmt.Errorf("-max-noncommitting requires -protocol")
	}
	if *fifo && *placements {
		return fmt.Errorf("choose either -fifo or -placements")
	}
	if *applied != "" && *discover == "" {
		return fmt.Errorf("-applied requires -discover")
	}
	var synthesize bool
	flags.Visit(func(f *flag.Flag) { synthesize = synthesize || f.Name == "receipts" })
	if synthesize && (*receipts <= 0 || *applied == "") {
		return fmt.Errorf("-receipts requires a positive key limit and -applied with a rollout log")
	}
	if *followup && !synthesize {
		return fmt.Errorf("-followup requires -receipts")
	}
	if *discover != "" {
		if *recurring || *local || *pool != "" || *replace != "" || *resize != "" || *calls != "" || *fifo || *placements {
			return fmt.Errorf("-discover requires its own link invocation")
		}
		options := link.ReceiptOptions{Limit: *receipts, Followup: *followup}
		report, certificate, err := link.PrepareDiscoveryWithReceipts(ctx, flags.Arg(0), *discover, *applied, options)
		if err != nil {
			return err
		}
		if synthesize {
			var data []byte
			data, report.Proof, err = verify.RenderReceipts(ctx, certificate, flags.Arg(0), *discover, *applied)
			if err == nil {
				var table link.ReceiptTable
				err = json.Unmarshal(data, &table)
				report.Applied.Rollout.Receipts = &table
			}
		} else {
			report.Proof, err = verify.CheckDiscovery(ctx, certificate, flags.Arg(0), *discover, *applied)
		}
		if err != nil {
			return err
		}
		return writeLink(certificate, &report, *proof)
	}
	if *local && *pool == "" {
		return fmt.Errorf("-local requires -repeat -pool")
	}
	if *pool != "" {
		if !*recurring || *replace != "" || *resize != "" || *calls != "" || *fifo || *placements {
			return fmt.Errorf("-pool requires -repeat with no other link modes")
		}
		report, certificate, err := link.PreparePool(ctx, flags.Arg(0), *pool)
		if err != nil {
			return err
		}
		if *local && report.Threshold == nil {
			if _, err := verify.Check(ctx, certificate); err != nil {
				return err
			}
			return fmt.Errorf("no local plan preserves progress even with exact queue depth (omit -local to inspect the obstruction)%s", report.LocalHint())
		}
		if *local && !*proof {
			plan, evidence, err := verify.RenderPoolPlan(ctx, certificate)
			if err != nil {
				return err
			}
			return writeJSON(struct {
				Format       string               `json:"format"`
				Participants []link.Input         `json:"participants"`
				Routes       []link.DirectedRoute `json:"routes"`
				Plan         json.RawMessage      `json:"plan"`
				Proof        verify.Evidence      `json:"proof"`
			}{"koto/pool-local/1", report.Participants, report.Routes, plan, evidence})
		}
		return printLink(ctx, certificate, &report, &report.Proof, *proof)
	}
	if *recurring {
		if *replace != "" || *resize != "" || *calls != "" {
			return fmt.Errorf("-repeat cannot be combined with -replace, -resize or -calls")
		}
		if *fifo {
			report, certificate, err := link.PrepareRecurringFIFO(flags.Arg(0))
			if err != nil {
				return err
			}
			return printLink(ctx, certificate, &report, &report.Proof, *proof)
		}
		if *placements {
			report, certificate, err := link.PrepareRecurringPlacements(ctx, flags.Arg(0))
			if err != nil {
				return err
			}
			return printLink(ctx, certificate, &report, &report.Proof, *proof)
		}
		report, certificate, err := link.PrepareRecurring(flags.Arg(0))
		if err != nil {
			return err
		}
		return printLink(ctx, certificate, &report, &report.Proof, *proof)
	}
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
	*evidence = checked
	return writeLink(certificate, report, emitLean)
}

func writeLink(certificate string, report any, emitLean bool) error {
	if emitLean {
		_, err := fmt.Fprint(os.Stdout, certificate)
		return err
	}
	return writeJSON(report)
}
