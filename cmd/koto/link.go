// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func linkEndpoints(args []string) error {
	flags := commandFlags("link")
	ports := flags.Bool("protocol", false, "compose protocol roles using the declared peers for data and ownership")
	role := flags.String("role", "", "compile a linked endpoint with -protocol or a native service with -protocol or -repeat")
	provider := flags.String("transport", "", "native urex provider for -role (framed or stream)")
	width := flags.Int("record-bytes", 1, "fixed Boolean record size for both peers of a native -repeat link")
	pkg := flags.String("package", "", "Go package name for a portable endpoint or native service")
	out := flags.String("o", "", "file to write for -role (.go, .hpp, .cs, .ts, .wasm)")
	check := flags.Bool("check", false, "compare the target and its proof with fresh -role output")
	limit := flags.Uint64("max-noncommitting", 0, "per-action retry allowance for -protocol only (default 0, every poll must commit)")
	proof := flags.Bool("emit-lean", false, "print the checked Lean certificate instead of the JSON result")
	discover := flags.String("discover", "", "check peer discovery under arrivals and departures for one communicating pair")
	applied := flags.String("applied", "", "check a handoff or rollout log and list the changes that preserve the peer")
	receipts := flags.Int("receipts", 0, "derive a minimum shared reply for a compatible rollout with at most this many grouped keys")
	followup := flags.Bool("followup", false, "with -receipts, retain one answer bit for later plans and count every withdrawal subset as a key")
	recurring := flags.Bool("repeat", false, "link recurring roles synchronously or with -fifo, -placements or -pool")
	pool := flags.String("pool", "", "derive optimal bit admissions from a shared slot budget, history and paused roles")
	local := flags.Bool("local", false, "emit the checked local admission plan for -pool")
	calls := flags.String("calls", "", "check host poll histories against the link (partial histories allowed with -protocol or -repeat)")
	fifo := flags.Bool("fifo", false, "derive the least uniform FIFO capacity for this execution or recording")
	placements := flags.Bool("placements", false, "derive every minimal allocation of directed FIFO slots")
	resize := flags.String("resize", "", "derive safe FIFO widths at a cut, with optional progress thresholds for one layout or every width")
	replace := flags.String("replace", "", "check a role change using named reports or derive its progress guard")
	timeout := flags.Duration("timeout", defaultProofTimeout, "proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if !errors.Is(err, flag.ErrHelp) {
			return err
		}
		return printHelp(flags, linkUsage, `Link one round or use -repeat for recurring roles.
By default, each send and its matching receive happen together.
Use -fifo to find the smallest uniform queue capacity or -placements
to list the minimal allocations by route.
With -repeat, use -pool budget.json to share a slot budget across roles.
Add -local to emit the admission instructions for each role.

Use -repeat -calls traces.json to check whether separate recordings
can describe the same point in a match. Add -fifo to find the minimum
queue capacity for those recordings and list the bits still in flight.

Use -discover policy.json to check a pair across changes in membership.
Add -applied log.json to check a handoff or rollout and list enabled changes.
Use -receipts N to minimize the reply for a rollout with at most N grouped keys.

Compile a linked endpoint with -protocol -role NAME -o endpoint.ts.
Omit -transport to supply your own transport on any target.
Use -package NAME -o role.go for a portable Go package.
Add -transport framed|stream for a native Go service, or use
-transport framed|stream -o main.go without -package for a command.

Use -repeat -role NAME -transport framed|stream -package NAME -o role.go
for a pair that each send one Boolean and receive one per turn. Match
the transport and -record-bytes at both ends.`)
	}
	if flags.NArg() != 1 || *timeout <= 0 {
		return fmt.Errorf("link requires one network manifest and a positive timeout")
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var compile, extra, sized bool
	flags.Visit(func(f *flag.Flag) {
		switch f.Name {
		case "role", "o", "check", "transport", "package":
			compile = true
		case "record-bytes":
			compile, sized = true, true
		case "protocol", "timeout", "repeat":
		default:
			extra = true
		}
	})
	if compile {
		if *recurring && (extra || *ports || *pkg == "" || *provider == "" || *role == "" || *out == "" || strings.HasSuffix(*out, "_test.go")) {
			return fmt.Errorf("expected -repeat -role NAME -transport framed|stream -package NAME -o file.go with optional -check")
		}
		if !*recurring && (extra || !*ports || sized || *role == "" || *out == "" || strings.HasSuffix(*out, "_test.go")) {
			return fmt.Errorf("expected -protocol -role NAME -o target with optional -check")
		}
		if err := checkTargetName(*out); err != nil {
			return err
		}
		path, ext := flags.Arg(0), filepath.Ext(*out)
		if *pkg != "" && ext != ".go" {
			return fmt.Errorf("-package requires a .go target")
		}
		if err := checkProjectionOutput(*out, *check); err != nil {
			return err
		}
		var b link.Backend
		var err error
		if *provider != "" {
			if ext != ".go" {
				return fmt.Errorf("expected -transport framed|stream -o file.go with optional -package NAME")
			}
			if *recurring {
				b, err = link.PrepareExchange(path, *role, *provider, *pkg, *width)
			} else {
				b, err = link.PrepareService(path, *role, *provider, *pkg)
			}
			if err == nil {
				_, err = verify.CheckBackend(ctx, b.Proof, path, b.Code)
			}
		} else {
			b, err = link.PrepareClient(path, *role, *pkg)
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
		return writeManifestArtifacts(files, b.Inputs)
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
	// An explicit zero requests a check even when it equals the default.
	var limitSet, synthesize bool
	flags.Visit(func(f *flag.Flag) {
		limitSet = limitSet || f.Name == "max-noncommitting"
		synthesize = synthesize || f.Name == "receipts"
	})
	if limitSet {
		return fmt.Errorf("-max-noncommitting requires -protocol")
	}
	if *fifo && *placements {
		return fmt.Errorf("choose either -fifo or -placements")
	}
	if *applied != "" && *discover == "" {
		return fmt.Errorf("-applied requires -discover")
	}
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
		report, certificate, err := link.PrepareDiscovery(ctx, flags.Arg(0), *discover, *applied, options)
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
		if *replace != "" || *resize != "" {
			return fmt.Errorf("-repeat cannot be combined with -replace or -resize")
		}
		if *calls != "" {
			if *placements {
				return fmt.Errorf("with -repeat -calls, omit -placements for rendezvous or replace it with -fifo for queues")
			}
			report, cert, err := link.PrepareRecordings(flags.Arg(0), *calls, *fifo)
			if err != nil {
				return err
			}
			report.Proof, err = verify.CheckPortLink(ctx, cert, flags.Arg(0), *calls)
			if err != nil {
				return err
			}
			if report.Conflict != "" {
				if *proof {
					if _, err := fmt.Fprint(os.Stdout, cert); err != nil {
						return err
					}
				}
				return fmt.Errorf("incompatible recordings (%s): %s", report.Delivery, report.Conflict)
			}
			return writeLink(cert, report, *proof)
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
		if err := jsoninput.Check(bytes.NewReader(raw)); err != nil {
			return fmt.Errorf("%s: %w", *calls, err)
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
