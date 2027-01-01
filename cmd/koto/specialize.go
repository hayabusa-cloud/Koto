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

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func specializePure(args []string) error {
	flags := flag.NewFlagSet("specialize", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	output := flags.String("o", "", "output expression or report (.json)")
	fuel := flags.Uint64("fuel", 64, "source step limit, or worker ticks with -budget (unused with -growth)")
	check := flags.Bool("check", false, "compare the saved result and proof with a fresh replay")
	prefixOnly := flags.Bool("prefix", false, "report the role calls reached within the step allowance")
	cycle := flags.Bool("cycle", false, "derive a recurring role schedule within the step allowance")
	growth := flags.Bool("growth", false, "derive growing rounds and the minimum number of distinct handoff reports")
	from := flags.String("from", "", "with -growth, compare the retained phase under previous role bindings")
	previous := flags.String("from-routes", "", "with -growth -routes, check a switch from this previous policy")
	routes := flags.String("routes", "", "with -growth, derive the report needed at each site across future moves")
	profile := flags.Bool("profile", false, "report setup and per-call costs of a closed pure utility")
	budget := flags.Bool("budget", false, "check every input to a pure utility, counting one tick per reduction and one to return")
	timeout := flags.Duration("timeout", defaultProofTimeout, "proof and rendering timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return printHelp(flags,
				"Usage: "+specializeUsage+"\n       "+growthUsage,
				"Use '-' to read a utility from standard input.",
				"With -budget, both 'fits' and 'exceeded' are successful checks. Read the JSON status on stdout.",
			)
		}
		return err
	}
	path := flags.Arg(0)
	if flags.NArg() != 1 || (path != "-" && filepath.Ext(path) != ".kir") || filepath.Ext(*output) != ".json" || *timeout <= 0 {
		return fmt.Errorf("specialize requires a .kir utility or '-', -o result.json and a positive timeout")
	}
	selected := false
	for _, enabled := range []bool{*prefixOnly, *cycle, *growth, *profile, *budget} {
		if selected && enabled {
			return fmt.Errorf("select only one of -prefix, -cycle, -growth, -profile or -budget")
		}
		selected = selected || enabled
	}
	if *from != "" && !*growth {
		return fmt.Errorf("-from requires -growth")
	}
	if *routes != "" && !*growth {
		return fmt.Errorf("-routes requires -growth")
	}
	if *previous != "" {
		if *routes == "" {
			return fmt.Errorf("-from-routes requires -growth and -routes")
		}
		if *previous != "-" && filepath.Ext(*previous) != ".json" {
			return fmt.Errorf("-from-routes requires a .json policy or '-'")
		}
		if *previous == "-" && (path == "-" || *routes == "-") {
			return fmt.Errorf("only one input can come from stdin")
		}
	}
	image, companion, err := readProgramInputs(path, *from, *routes)
	if err != nil {
		return err
	}
	var cert string
	var old []byte
	switch {
	case *previous != "":
		old, err = readInput(*previous)
		if err == nil {
			cert, err = lang.RouteTransferCertificate(image, old, companion)
		}
	case *routes != "":
		cert, err = lang.RouteCertificate(image, companion)
	case *growth:
		cert, err = lang.GrowthCertificate(image, companion)
	case *cycle:
		cert, err = lang.CycleCertificate(image, *fuel)
	case *profile:
		cert, err = lang.ProfileCertificate(image, *fuel)
	case *budget:
		cert, err = lang.BudgetCertificate(image, *fuel)
	default:
		cert, err = lang.SpecializationCertificate(image, *fuel, *prefixOnly)
	}
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var data []byte
	if *previous != "" {
		data, err = verify.RenderRouteTransfer(ctx, cert, image, old, companion)
	} else if *routes != "" {
		data, err = verify.RenderRelocationTable(ctx, cert, image, companion)
	} else if *from != "" {
		data, err = verify.RenderRelocationTable(ctx, cert, companion, image)
	} else {
		data, err = verify.RenderSpecialization(ctx, cert, image)
	}
	if err != nil {
		if *growth {
			return fmt.Errorf("deriving growing rounds: %w", err)
		}
		return fmt.Errorf("specializing the utility with -fuel %d: %w", *fuel, err)
	}
	files := []artifact{{*output, data}, {*output + ".proof.lean", []byte(cert)}}
	if *check {
		if !*budget {
			return checkArtifacts(files)
		}
		err = compareArtifacts(files)
	} else {
		err = writeArtifacts(files, path, *from, *routes, *previous)
	}
	if err != nil {
		return err
	}
	if *budget {
		// Pass through Lean's verdict only after both artifacts are saved or matched.
		_, err = os.Stdout.Write(data)
		return err
	}
	return reportf("verified the result and wrote %s\n", *output)
}
