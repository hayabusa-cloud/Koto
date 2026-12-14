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

func projectTarget(args []string) error {
	flags := flag.NewFlagSet("target", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	output := flags.String("o", "", "native target path, or .json bindings with -bind")
	module := flags.String("bind", "", "bind the checked utility to an existing .wasm module")
	from := flags.String("from", "", "with -block round or resume, generate one layout for both bindings")
	routes := flags.String("routes", "", "with -block resume, compile or bind one layout for every site reachable from the entry")
	phase := flags.Uint64("phase", 0, "with -block resume -bind, select a zero-based reply phase")
	var block string
	flags.Func("block", "compile a stem, period, counted round or repeating resume block", func(value string) error {
		if value != "stem" && value != "period" && value != "round" && value != "resume" {
			return fmt.Errorf("select stem, period, round or resume")
		}
		block = value
		return nil
	})
	check := flags.Bool("check", false, "compare both saved files with a fresh projection")
	fuel := flags.Uint64("fuel", 64, "maximum symbolic source steps for a pure utility")
	timeout := flags.Duration("timeout", 2*time.Minute, "proof and rendering timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Println("Usage: koto target [-check] [-fuel steps] [-block stem|period|round|resume [-from old.kir|-routes policy.json]] -o file.{go,hpp,cs,ts,wasm} source.koto | program.kir | -")
			fmt.Println("       koto target [-check] [-fuel steps] [-block stem|period|round|resume] -bind module.wasm [-phase n|-routes policy.json] -o bindings.json utility.kir | -")
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return err
	}
	path := flags.Arg(0)
	ext := filepath.Ext(path)
	if flags.NArg() != 1 || (path != "-" && ext != ".koto" && ext != ".kir") || *output == "" || *timeout <= 0 {
		return fmt.Errorf("target requires a .koto source, .kir image, or '-', -o with a target filename, and a positive timeout")
	}
	if *module != "" && (ext == ".koto" || filepath.Ext(*module) != ".wasm" || filepath.Ext(*output) != ".json") {
		return fmt.Errorf("-bind requires a utility image, a .wasm module and a .json output")
	}
	if *from != "" && ((block != "round" && block != "resume") || *module != "") {
		return fmt.Errorf("-from requires -block round or resume without -bind")
	}
	if block != "resume" || *module == "" || *routes != "" {
		var hasPhase bool
		flags.Visit(func(f *flag.Flag) { hasPhase = hasPhase || f.Name == "phase" })
		if hasPhase {
			return fmt.Errorf("-phase requires -block resume with -bind and without -routes")
		}
	}
	if *routes != "" && block != "resume" {
		return fmt.Errorf("-routes requires -block resume")
	}
	input, companion, err := readProgramInputs(path, *from, *routes)
	if err != nil {
		return err
	}
	if block != "" && (ext == ".koto" || !lang.IsUtilityImage(input)) {
		return fmt.Errorf("-block requires a koto/roles/1 role body")
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var certificate, description string
	var data []byte
	if p, readErr := lang.ReadProtocol(path, input); readErr != nil {
		return readErr
	} else if p != nil {
		if *module != "" || block != "" {
			return fmt.Errorf("protocol target takes a whole endpoint without -bind or -block")
		}
		certificate = p.TargetCertificate(input)
		data, err = verify.RenderTarget(ctx, certificate, input, nil, filepath.Ext(*output))
		description = "the protocol client"
	} else if *module != "" {
		wasm, readErr := os.ReadFile(*module)
		if readErr != nil {
			return readErr
		}
		if *routes != "" {
			certificate, err = lang.RouteBindingCertificate(input, companion, wasm)
		} else if block == "resume" {
			certificate, err = lang.ResumeBindingCertificate(input, wasm, *phase)
		} else {
			certificate, err = lang.UtilityBindingCertificate(input, wasm, *fuel, block)
		}
		if err != nil {
			return err
		}
		if *routes != "" {
			data, err = verify.RenderRouteBindings(ctx, certificate, input, companion, wasm)
		} else {
			data, err = verify.RenderUtilityBindings(ctx, certificate, input, wasm)
		}
		description = "the utility's import bindings"
	} else {
		first := input
		var second []byte
		if *routes != "" {
			certificate, err = lang.RouteCertificate(input, companion)
			description = "the shared resume block"
			second = companion
		} else if *from != "" {
			certificate, err = lang.SharedTargetCertificate(input, companion, block)
			description = "the shared " + block + " block"
			first, second = companion, input
		} else {
			certificate, description, err = projection(path, input, *fuel, block)
		}
		if err != nil {
			return err
		}
		data, err = verify.RenderTarget(ctx, certificate, first, second, filepath.Ext(*output))
	}
	if err != nil {
		return err
	}
	files := []artifact{{*output, data}, {*output + ".proof.lean", []byte(certificate)}}
	if *check {
		return checkArtifacts(files)
	}
	if err := writeArtifacts(files, path, *from, *routes, *module); err != nil {
		return err
	}
	fmt.Printf("projected %s to %s\n", description, *output)
	return nil
}

func projection(path string, input []byte, fuel uint64, block string) (string, string, error) {
	role, err := lang.ReadRole(path, input)
	if err != nil {
		return "", "", err
	}
	if role != nil {
		return role.Certificate(role.Code, role.Image, true), fmt.Sprintf("role %s (%d instructions)", role.Name, len(role.Code)), nil
	}
	if filepath.Ext(path) != ".koto" && lang.IsUtilityImage(input) {
		certificate, err := lang.UtilityTargetCertificate(input, fuel, block)
		if block == "round" {
			return certificate, "the utility's counted round", err
		}
		if block == "resume" {
			return certificate, "the utility's repeating resume block", err
		}
		if block != "" {
			return certificate, "the recurring utility's " + block, err
		}
		return certificate, "the checked utility", err
	}
	endpoint, err := readEndpoint(path, input)
	if err != nil {
		return "", "", err
	}
	tree, out, err := endpoint.Elaborate()
	if err != nil {
		return "", "", err
	}
	graph := endpoint.PortableGraph(tree)
	return lang.TargetCertificate(endpoint, tree, out, graph),
		fmt.Sprintf("%d checked instructions", len(graph)), nil
}
