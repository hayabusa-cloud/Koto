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
	check := flags.Bool("check", false, "compare both saved files with a fresh projection")
	fuel := flags.Uint64("fuel", 64, "maximum symbolic source steps for a pure utility")
	timeout := flags.Duration("timeout", 2*time.Minute, "proof and rendering timeout")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Println("Usage: koto target [-check] [-fuel steps] -o file.{go,hpp,cs,ts,wasm} program.kir")
			fmt.Println("       koto target [-check] [-fuel steps] -bind module.wasm -o bindings.json program.kir")
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return err
	}
	if flags.NArg() != 1 || filepath.Ext(flags.Arg(0)) != ".kir" || *output == "" || *timeout <= 0 {
		return fmt.Errorf("target requires one .kir input, -o with a target filename, and a positive timeout")
	}
	if *module != "" && (filepath.Ext(*module) != ".wasm" || filepath.Ext(*output) != ".json") {
		return fmt.Errorf("-bind requires a .wasm module and a .json output")
	}
	path := flags.Arg(0)
	image, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	var certificate, description string
	var data []byte
	if *module != "" {
		wasm, readErr := os.ReadFile(*module)
		if readErr != nil {
			return readErr
		}
		certificate, err = lang.UtilityBindingCertificate(image, wasm, *fuel)
		if err != nil {
			return err
		}
		data, err = verify.RenderUtilityBindings(ctx, certificate, image, wasm)
		description = "the utility's import bindings"
	} else {
		certificate, description, err = projection(path, image, *fuel)
		if err != nil {
			return err
		}
		data, err = verify.RenderTarget(ctx, certificate, image, filepath.Ext(*output))
	}
	if err != nil {
		return err
	}
	files := []artifact{{*output, data}, {*output + ".proof.lean", []byte(certificate)}}
	if *check {
		return checkArtifacts(files)
	}
	if err := writeArtifacts(files); err != nil {
		return err
	}
	fmt.Printf("projected %s to %s\n", description, *output)
	return nil
}

func projection(path string, image []byte, fuel uint64) (string, string, error) {
	if lang.IsUtilityImage(image) {
		certificate, err := lang.UtilityTargetCertificate(image, fuel)
		return certificate, "the checked utility", err
	}
	endpoint, err := lang.ReadEndpoint(path, image)
	if err != nil {
		return "", "", err
	}
	tree, out, err := endpoint.Elaborate()
	if err != nil {
		return "", "", err
	}
	return lang.TargetCertificate(endpoint, tree, out, endpoint.Image),
		fmt.Sprintf("%d checked instructions", len(endpoint.Image)), nil
}
