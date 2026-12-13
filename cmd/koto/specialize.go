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
	"time"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func specializePure(args []string) error {
	flags := flag.NewFlagSet("specialize", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	output := flags.String("o", "", "output expression and call count (.json)")
	fuel := flags.Uint64("fuel", 64, "maximum source reduction steps for the symbolic run")
	check := flags.Bool("check", false, "compare the saved result and proof with a fresh replay")
	prefixOnly := flags.Bool("prefix", false, "report the role calls reached within the step allowance")
	profile := flags.Bool("profile", false, "report setup and per-call costs of a closed pure utility")
	timeout := flags.Duration("timeout", 2*time.Minute, "proof and rendering timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Println("Usage: koto specialize [-check] [-prefix|-profile] [-fuel steps] -o result.json program.kir | -")
			fmt.Println("Use '-' to read a utility from standard input.")
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return err
	}
	path := flags.Arg(0)
	if flags.NArg() != 1 || (path != "-" && filepath.Ext(path) != ".kir") || filepath.Ext(*output) != ".json" || *timeout <= 0 {
		return fmt.Errorf("specialize requires a .kir utility or '-', -o result.json and a positive timeout")
	}
	if *prefixOnly && *profile {
		return fmt.Errorf("select either -prefix or -profile")
	}
	image, err := readInput(path)
	if err != nil {
		return err
	}
	var cert string
	if *profile {
		cert, err = lang.ProfileCertificate(image, *fuel)
	} else {
		cert, err = lang.SpecializationCertificate(image, *fuel, *prefixOnly)
	}
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	data, err := verify.RenderSpecialization(ctx, cert, image)
	if err != nil {
		return fmt.Errorf("specializing the typed utility with %d source steps: %w", *fuel, err)
	}
	files := []artifact{{*output, data}, {*output + ".proof.lean", []byte(cert)}}
	if *check {
		return checkArtifacts(files)
	}
	if err := writeArtifacts(files); err != nil {
		return err
	}
	fmt.Printf("verified the pure utility and wrote %s\n", *output)
	return nil
}
