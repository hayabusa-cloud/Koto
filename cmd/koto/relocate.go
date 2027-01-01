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
	"code.hybscloud.com/koto/internal/paths"
	"code.hybscloud.com/koto/internal/verify"
)

func relocateEndpoint(args []string) error {
	flags := flag.NewFlagSet("relocate", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	var via []string
	flags.Func("via", "include a finite intermediate `endpoint` (repeat in revision order)", func(path string) error {
		if path == "" {
			return fmt.Errorf("-via requires a nonempty path")
		}
		via = append(via, path)
		return nil
	})
	pc := flags.Int("pc", -1, "current address in the old layout")
	history := flags.Bool("history", false, "track the exact replacement address from entry for finite endpoints or recurring roles")
	against := flags.String("against", "", "preserve a reference service's laws and every pending request or reply")
	output := flags.String("o", "", "JSON resume table, or a Lean certificate for -pc")
	check := flags.Bool("check", false, "verify the saved output and its proof without writing")
	hostReport := flags.String("host-report", "", "with -check, match the table to its embedded input in the Go host's adjacent compilation report")
	const usage = relocateTableUsage + "\n       " + relocatePCUsage
	timeout := flags.Duration("timeout", defaultProofTimeout, "proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return printHelp(flags, fmt.Sprintf(`Usage: %s

Use a .koto source for the compiler's layout or a .kir image for its exact
addresses. Use '-' for one endpoint on standard input.

For finite endpoints, -via checks each move in order and writes one table.
A null entry keeps the original worker in place, even if a direct move
would be possible. Repeat the same arguments with -check to verify the
table and its .proof.lean companion.

For an exact destination after the actual polls, install -history from
entry. Start the tag at zero, update it on commits and keep it on retries.
Each table[pc][tag] holds [destination, onFalse, onTrue].

Flags:`, usage))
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
	if *against != "" && (*history || filepath.Ext(*against) != ".koto") {
		return fmt.Errorf("-against requires a .koto reference service and cannot be used with -history")
	}
	if len(via) != 0 && (single || *history || *against != "") {
		return fmt.Errorf("-via requires a finite resume table and cannot be used with -pc, -history or -against")
	}
	paths := append([]string{flags.Arg(0)}, via...)
	paths = append(paths, flags.Arg(1))
	stdin := false
	for _, path := range paths {
		if path == "-" {
			if stdin {
				return fmt.Errorf("only one endpoint can come from stdin")
			}
			stdin = true
		}
	}
	endpoints := make([]lang.Endpoint, len(paths))
	roles := make([]*lang.Role, len(paths))
	data := make([][]byte, len(paths))
	for i, path := range paths {
		if ext := filepath.Ext(path); path != "-" && ext != ".kir" && ext != ".koto" {
			return fmt.Errorf("expected a .koto source, .kir image, or '-', got %s", path)
		}
		src, err := readInput(path)
		if err != nil {
			return err
		}
		endpoint, role, err := lang.ReadProgram(path, src)
		if err != nil {
			return err
		}
		if role != nil && len(via) != 0 {
			return fmt.Errorf("-via requires finite endpoints, got a recurring role in %s", path)
		}
		endpoints[i], roles[i], data[i] = endpoint, role, src
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var files []artifact
	var to int
	var certificate string
	var err error
	var reference []byte
	if *against != "" {
		if roles[0] == nil || roles[1] == nil {
			return fmt.Errorf("-against requires two services")
		}
		reference, err = os.ReadFile(*against)
		if err != nil {
			return err
		}
		required, parseErr := lang.ReadRole(*against, reference)
		if parseErr != nil {
			return parseErr
		}
		to, certificate, err = roles[0].ServiceRelocation(roles[1], required, *pc)
	} else if roles[0] != nil || roles[1] != nil {
		if roles[0] == nil || roles[1] == nil {
			return fmt.Errorf("recurring relocation requires two recurring roles")
		}
		if *history {
			certificate, err = roles[0].RoleHistory(roles[1])
		} else {
			to, certificate, err = roles[0].RoleRelocation(roles[1], *pc)
		}
	} else if *history {
		certificate, err = endpoints[0].History(endpoints[1])
	} else if single {
		to, certificate, err = endpoints[0].Relocation(endpoints[1], *pc)
	} else {
		certificate, err = lang.RelocationPath(endpoints)
	}
	if err != nil {
		return err
	}
	var table []byte
	switch {
	case reference != nil:
		table, err = verify.VerifyServiceChange(ctx, certificate, data[0], data[1], reference, single)
	case single:
		_, err = verify.CheckReplacement(ctx, certificate, data[0], data[1])
	default:
		table, err = verify.RenderRelocationTable(ctx, certificate, data...)
	}
	if err != nil {
		return err
	}
	if single {
		files = []artifact{{*output, []byte(certificate)}}
	} else {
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
	if err := writeArtifacts(files, append(paths, *against)...); err != nil {
		return err
	}
	if single {
		return reportf("resume at %d (old address %d)\n", to, *pc)
	}
	return nil
}

// The host may embed a different backing file under the table's logical name.
func checkEmbeddedTable(reportPath string, table artifact) error {
	host, err := paths.Resolve(parentDir(reportPath))
	if err != nil {
		return err
	}
	path, err := paths.Entry(table.path)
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
