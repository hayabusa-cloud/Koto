// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func inferConstructor(args []string) error {
	flags := flag.NewFlagSet("infer", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	timeout := flags.Duration("timeout", defaultProofTimeout, "proof-checking timeout")
	if err := flags.Parse(args); err != nil {
		if !errors.Is(err, flag.ErrHelp) {
			return err
		}
		return printHelp(flags, "Usage: koto infer [flags] 'expression'\n\nInfer the principal type scheme of a closed constructor expression and check it in Lean.")
	}
	if flags.NArg() != 1 || *timeout <= 0 {
		return fmt.Errorf("infer requires one quoted constructor expression and a positive timeout")
	}
	scheme, certificate, err := lang.InferConstructor(strings.NewReader(flags.Arg(0)))
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	if _, err := verify.Check(ctx, certificate); err != nil {
		return err
	}
	_, err = fmt.Println(scheme)
	return err
}
