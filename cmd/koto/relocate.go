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

func relocateEndpoint(args []string) error {
	flags := flag.NewFlagSet("relocate", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	pc := flags.Int("pc", -1, "current address in the old layout")
	history := flags.Bool("history", false, "track the exact replacement address from entry for two recurring roles")
	output := flags.String("o", "", "JSON resume table, or a Lean certificate for -pc")
	check := flags.Bool("check", false, "verify the saved output and its proof without writing")
	hostReport := flags.String("host-report", "", "with -check, match the table to its embedded input in the Go host's adjacent compilation report")
	const usage = "koto relocate [-check [-host-report target.go.json]] [-history] -o resume.json OLD NEW\n       koto relocate [-check] -pc address -o change.lean OLD NEW\n       Each endpoint is a .koto source or .kir image. Use - for one input on stdin."
	timeout := flags.Duration("timeout", 2*time.Minute, "proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Println("Usage: " + usage)
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return err
	}
	var single bool
	flags.Visit(func(f *flag.Flag) {
		if f.Name == "pc" {
			single = true
		}
	})
	ext := filepath.Ext(*output)
	if flags.NArg() != 2 || *timeout <= 0 || (single && (*pc < 0 || ext != ".lean")) || (!single && ext != ".json") {
		return fmt.Errorf("usage: %s (timeout must be positive)", usage)
	}
	if *hostReport != "" && (!*check || single) {
		return fmt.Errorf("-host-report requires -check on a resume table")
	}
	if *history && single {
		return fmt.Errorf("-history needs the full table from entry and cannot be used with -pc")
	}
	if flags.Arg(0) == "-" && flags.Arg(1) == "-" {
		return fmt.Errorf("only one endpoint can come from stdin")
	}
	var endpoints [2]lang.Endpoint
	var roles [2]*lang.Role
	var data [2][]byte
	for i, path := range flags.Args() {
		if ext := filepath.Ext(path); path != "-" && ext != ".kir" && ext != ".koto" {
			return fmt.Errorf("expected a .koto source, .kir image, or '-', got %s", path)
		}
		src, err := readInput(path)
		if err != nil {
			return err
		}
		roles[i], err = lang.ReadRole(path, src)
		if err == nil && roles[i] == nil {
			endpoints[i], err = readEndpoint(path, src)
		}
		if err != nil {
			return err
		}
		data[i] = src
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var files []artifact
	var to int
	var certificate string
	var err error
	if *history || roles[0] != nil || roles[1] != nil {
		if roles[0] == nil || roles[1] == nil {
			return fmt.Errorf("recurring relocation requires two recurring roles")
		}
		if *history {
			certificate, err = roles[0].RoleHistory(roles[1])
		} else {
			to, certificate, err = roles[0].RoleRelocation(roles[1], *pc)
		}
	} else if single {
		to, certificate, err = endpoints[0].Relocation(endpoints[1], *pc)
	} else {
		certificate, err = endpoints[0].RelocationTable(endpoints[1])
	}
	if err != nil {
		return err
	}
	if single {
		if _, err := verify.CheckReplacement(ctx, certificate, data[0], data[1]); err != nil {
			return err
		}
		files = []artifact{{*output, []byte(certificate)}}
	} else {
		table, err := verify.RenderRelocationTable(ctx, certificate, data[0], data[1])
		if err != nil {
			return err
		}
		files = []artifact{{*output, table}, {*output + ".proof.lean", []byte(certificate)}}
	}
	if *check {
		if *hostReport != "" {
			if err := checkEmbeddedTable(*hostReport, files[0]); err != nil {
				return err
			}
		}
		return checkArtifacts(files)
	}
	if err := writeArtifacts(files, flags.Args()...); err != nil {
		return err
	}
	if single {
		fmt.Printf("resume at %d (old address %d)\n", to, *pc)
	}
	return nil
}

// The host may embed a different backing file under the table's logical name.
func checkEmbeddedTable(reportPath string, table artifact) error {
	host, err := filepath.Abs(filepath.Dir(reportPath))
	if err != nil {
		return err
	}
	path, err := filepath.Abs(table.path)
	if err != nil {
		return err
	}
	name, err := filepath.Rel(host, path)
	if err != nil || !filepath.IsLocal(name) {
		return fmt.Errorf("table %s is outside the host package %s", table.path, host)
	}
	record, err := readEvidence(reportPath)
	if err != nil {
		return err
	}
	name = filepath.ToSlash(name)
	digest, found := record.Host.Embedded[name]
	if !found {
		return fmt.Errorf("%s has no embedded host input %q", reportPath, name)
	}
	if digest != verify.Digest(table.data) {
		return fmt.Errorf("embedded host input %q in %s differs from the certified resume table", name, reportPath)
	}
	return nil
}
