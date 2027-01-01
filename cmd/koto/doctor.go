// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bufio"
	"context"
	"errors"
	"flag"
	"fmt"
	"go/version"
	"io"
	"os"
	"runtime"
	"strings"
	"time"

	"code.hybscloud.com/koto/internal/process"
	"code.hybscloud.com/koto/internal/verify"
)

func doctor(args []string) error {
	flags := flag.NewFlagSet("doctor", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	jsonOutput := flags.Bool("json", false, "report tool availability as JSON, including failures")
	timeout := flags.Duration("timeout", 10*time.Second, "combined tool inspection timeout")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return printHelp(flags, "Usage: koto doctor [-json] [-timeout duration]\n\nCheck installed Go and the embedded Lean/Lake pin without installing or building.\nSuccess establishes tool availability only, not proof or host acceptance.\n\nFlags:")
		}
		return fmt.Errorf("doctor: %w; run 'koto doctor -h' for usage", err)
	}
	if flags.NArg() != 0 || *timeout <= 0 {
		return fmt.Errorf("doctor takes no positional arguments and requires a positive -timeout")
	}
	identity, err := verify.Identity("")
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	type toolCheck struct {
		Name    string `json:"name"`
		Version string `json:"version,omitempty"`
		Error   string `json:"error,omitempty"`
	}
	report := struct {
		Format       string      `json:"format"`
		Ready        bool        `json:"ready"`
		BinaryGo     string      `json:"binary_go"`
		Toolchain    string      `json:"lean_toolchain"`
		InputsSHA256 string      `json:"proof_inputs_sha256"`
		Checks       []toolCheck `json:"checks"`
		Scope        string      `json:"scope"`
	}{
		Format: "koto/doctor/1", Ready: true, BinaryGo: runtime.Version(),
		Toolchain: identity.Toolchain, InputsSHA256: identity.InputsSHA256,
		Scope: "tool availability only; run koto-validate for standalone acceptance",
	}
	for _, name := range []string{"go", "lean/lake"} {
		var result string
		var err error
		if name == "go" {
			result, err = inspectGo(ctx)
		} else {
			result, err = verify.InspectToolchain(ctx)
		}
		check := toolCheck{Name: name, Version: result}
		if err != nil {
			report.Ready = false
			check.Error = err.Error()
		}
		report.Checks = append(report.Checks, check)
	}
	if *jsonOutput {
		if err := writeJSON(report); err != nil {
			return err
		}
	} else {
		out := bufio.NewWriter(os.Stdout)
		fmt.Fprintf(out, "Koto; built with %s\nLean pin: %s\nProof inputs: %s\n", report.BinaryGo, report.Toolchain, report.InputsSHA256)
		for _, check := range report.Checks {
			if check.Error != "" {
				fmt.Fprintf(out, "FAIL %s: %s\n", check.Name, check.Error)
			} else {
				fmt.Fprintf(out, "PASS %s: %s\n", check.Name, check.Version)
			}
		}
		fmt.Fprintln(out, report.Scope)
		if err := out.Flush(); err != nil {
			return err
		}
	}
	if !report.Ready {
		return fmt.Errorf("toolchain prerequisites failed")
	}
	return nil
}

func inspectGo(ctx context.Context) (string, error) {
	cmd := process.Command(ctx, "go", "version")
	// Inspect the installed command without enabling toolchain selection/downloads.
	for _, setting := range os.Environ() {
		if key, _, _ := strings.Cut(setting, "="); key != "GOTOOLCHAIN" {
			cmd.Env = append(cmd.Env, setting)
		}
	}
	cmd.Env = append(cmd.Env, "GOTOOLCHAIN=local")
	output, err := cmd.CombinedOutput()
	if err != nil {
		return "", fmt.Errorf("inspect installed Go: %w\n%s", process.WithContextError(ctx, err), output)
	}
	const minimumGo = "1.27"
	fields := strings.Fields(string(output))
	if len(fields) < 3 || fields[0] != "go" || fields[1] != "version" ||
		!version.IsValid(fields[2]) || version.Compare(fields[2], "go"+minimumGo+".0") < 0 {
		return "", fmt.Errorf("Go %s+ required; found %s", minimumGo, strings.TrimSpace(string(output)))
	}
	return strings.TrimSpace(string(output)), nil
}
