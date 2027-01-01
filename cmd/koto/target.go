// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func targetSuffix(language string) string {
	return map[string]string{"go": ".go", "cpp": ".hpp", "cs": ".cs", "ts": ".ts", "wasm": ".wasm"}[language]
}

func compileOutput(source, output, target, host string) (string, error) {
	ext := targetSuffix(target)
	if target != "" && ext == "" {
		return "", fmt.Errorf("unknown target %q, choose go, cpp, cs, ts or wasm\n  To name the output file, use -o", target)
	}
	if output != "" {
		if ext != "" && filepath.Ext(output) != ext {
			return "", fmt.Errorf("-target %s requires a %s output", target, ext)
		}
		return output, nil
	}
	if source == "-" {
		return "", fmt.Errorf("compile from stdin requires -o")
	}
	if ext == "" {
		ext = ".go"
	}
	output = strings.TrimSuffix(source, filepath.Ext(source)) + "_koto" + ext
	if host != "" {
		// Preserve the host path through the existence checks below.
		output = host + string(filepath.Separator) + filepath.Base(output)
	}
	// An inferred path must not take over an existing hand-written file.
	targetExists, err := inferredArtifact(output)
	if err != nil {
		return "", err
	}
	proofExists, err := inferredArtifact(output + ".proof.lean")
	if err != nil {
		return "", err
	}
	if targetExists && !proofExists {
		return "", fmt.Errorf("%s already exists without a certificate, choose -o explicitly", output)
	}
	if proofExists && !targetExists {
		return "", fmt.Errorf("%s.proof.lean already exists without its target, choose -o explicitly", output)
	}
	// Even without -host, an embedded Go block can write a third file.
	if ext == ".go" {
		recordExists, err := inferredArtifact(output + ".json")
		if err != nil {
			return "", err
		}
		if recordExists && !targetExists {
			return "", fmt.Errorf("%s.json already exists without its target, choose -o explicitly", output)
		}
		if targetExists && !recordExists {
			// The previous build determines whether this pair needs a record.
			file, err := os.Open(output)
			if err != nil {
				return "", err
			}
			defer file.Close()
			bound, err := gogen.HasHostHeader(file)
			if err != nil {
				return "", err
			}
			if bound {
				return "", fmt.Errorf("%s.json is missing for the Go host\n  Restore the record or choose -o explicitly", output)
			}
		}
	}
	return output, nil
}

// Rename replaces a link itself. Only a regular file at the inferred name
// can count as part of an existing set of compiler outputs.
func inferredArtifact(path string) (bool, error) {
	info, err := os.Lstat(path)
	if errors.Is(err, os.ErrNotExist) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	if !info.Mode().IsRegular() {
		return false, fmt.Errorf("%s is not a regular file, choose another path with -o", path)
	}
	return true, nil
}

type utilityOptions struct {
	block, from, routes, module string
	phase, fuel                 uint64
}

func (u *utilityOptions) register(flags *flag.FlagSet) {
	flags.StringVar(&u.module, "bind", "", "bind a utility to a .wasm module and produce JSON")
	flags.StringVar(&u.from, "from", "", "share a round or resume block with a previous .kir utility")
	flags.StringVar(&u.routes, "routes", "", "use one resume layout for all reachable sites in a policy")
	flags.Uint64Var(&u.phase, "phase", 0, "with -block resume -bind, select a zero-based reply phase")
	flags.Uint64Var(&u.fuel, "fuel", 64, "maximum symbolic source steps for a pure utility")
	flags.Func("block", "compile a stem, period, round or resume block", func(value string) error {
		switch value {
		case "stem", "period", "round", "resume":
			u.block = value
			return nil
		}
		return fmt.Errorf("select stem, period, round or resume")
	})
}

// requireImage distinguishes explicit utility requests from the default
// projection, which accepts both endpoints and utility images.
func (u utilityOptions) requireImage(flags *flag.FlagSet, output string) (bool, error) {
	var phase, fuel bool
	flags.Visit(func(f *flag.Flag) {
		phase = phase || f.Name == "phase"
		fuel = fuel || f.Name == "fuel"
	})
	if u.module != "" && (filepath.Ext(u.module) != ".wasm" || filepath.Ext(output) != ".json") {
		return false, fmt.Errorf("-bind requires a utility image, a .wasm module and a .json output")
	}
	if u.from != "" && ((u.block != "round" && u.block != "resume") || u.module != "") {
		return false, fmt.Errorf("-from requires -block round or resume without -bind")
	}
	if phase && (u.block != "resume" || u.module == "" || u.routes != "") {
		return false, fmt.Errorf("-phase requires -block resume with -bind and without -routes")
	}
	if u.routes != "" && u.block != "resume" {
		return false, fmt.Errorf("-routes requires -block resume")
	}
	if fuel && (u.block == "round" || u.block == "resume") {
		return false, fmt.Errorf("-block %s derives its layout without -fuel", u.block)
	}
	if u.block == "" && u.module == "" && !fuel {
		return false, nil
	}
	if output == "" {
		return false, fmt.Errorf("check requires -target to recheck a utility artifact")
	}
	if path := flags.Arg(0); path != "-" && filepath.Ext(path) != ".kir" {
		return false, fmt.Errorf("utility options require a .kir image or '-'")
	}
	return true, nil
}

func (u utilityOptions) project(ctx context.Context, path, output string, input, companion []byte, check bool) error {
	if u.module != "" {
		return u.bind(ctx, path, output, input, companion, check)
	}
	sources := [][]byte{input}
	var certificate, description string
	var err error
	switch {
	case u.routes != "":
		certificate, err = lang.RouteCertificate(input, companion)
		description = "the shared resume block"
		sources = append(sources, companion)
	case u.from != "":
		certificate, err = lang.SharedTargetCertificate(input, companion, u.block)
		description = "the shared " + u.block + " block"
		sources = [][]byte{companion, input}
	default:
		certificate, err = lang.UtilityTargetCertificate(input, u.fuel, u.block)
		description = "the checked utility"
		if u.block != "" {
			description = "the utility's " + u.block + " block"
		}
	}
	if err != nil {
		return err
	}
	return emitProjection(ctx, verify.Main, certificate, description, sources, output, check, path, u.from, u.routes)
}

func (u utilityOptions) bind(ctx context.Context, path, output string, input, companion []byte, check bool) error {
	wasm, err := os.ReadFile(u.module)
	if err != nil {
		return err
	}
	var certificate string
	switch {
	case u.routes != "":
		certificate, err = lang.RouteBindingCertificate(input, companion, wasm)
	case u.block == "resume":
		certificate, err = lang.ResumeBindingCertificate(input, wasm, u.phase)
	default:
		certificate, err = lang.UtilityBindingCertificate(input, wasm, u.fuel, u.block)
	}
	if err != nil {
		return err
	}
	var data []byte
	if u.routes != "" {
		data, err = verify.RenderRouteBindings(ctx, certificate, input, companion, wasm)
	} else {
		data, err = verify.RenderUtilityBindings(ctx, certificate, input, wasm)
	}
	if err != nil {
		return err
	}
	return publishProjection(certificate, "the utility's import bindings", data, output, check, path, u.routes, u.module)
}

// Portable endpoints, linked services and handoff monitors do not produce
// host records. Replacing a bound machine would attach its record to new code.
func checkProjectionOutput(output string, replay bool) error {
	if replay || filepath.Ext(output) != ".go" {
		return nil
	}
	_, err := os.Lstat(output + ".json")
	if errors.Is(err, os.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	return fmt.Errorf("%s has a host record, choose a different output path", output)
}

func emitProjection(ctx context.Context, entry verify.Entry, certificate, description string, sources [][]byte, output string, check bool, inputs ...string) error {
	if err := checkProjectionOutput(output, check); err != nil {
		return err
	}
	data, err := entry.RenderTarget(ctx, certificate, sources, filepath.Ext(output))
	if err != nil {
		return err
	}
	return publishProjection(certificate, description, data, output, check, inputs...)
}

func publishProjection(certificate, description string, data []byte, output string, check bool, inputs ...string) error {
	files := []artifact{{output, data}, {output + ".proof.lean", []byte(certificate)}}
	if check {
		return checkArtifacts(files)
	}
	if err := writeArtifacts(files, inputs...); err != nil {
		return err
	}
	return reportf("projected %s to %s\n", description, output)
}

func endpointProjection(port *lang.Protocol, endpoint lang.Endpoint, role *lang.Role, input []byte) (string, string, error) {
	if port != nil {
		return port.TargetCertificate(input), "the protocol client", nil
	}
	if role != nil {
		return role.Certificate(role.Code, role.Image, true), fmt.Sprintf("role %s (%d instructions)", role.Name, len(role.Code)), nil
	}
	tree, out, err := endpoint.Elaborate()
	if err != nil {
		return "", "", err
	}
	graph := endpoint.Graph(tree)
	return lang.TargetCertificate(endpoint, tree, out, graph),
		fmt.Sprintf("%d checked instructions", len(graph)), nil
}
