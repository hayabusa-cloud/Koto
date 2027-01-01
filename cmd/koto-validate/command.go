// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"
	"time"

	"code.hybscloud.com/koto/internal/process"
)

// A package test or proof invocation may take a different share of the
// acceptance budget on different hosts. The enclosing context owns the limit.
func budgetedArgs(args []string, remaining time.Duration) []string {
	switch {
	case len(args) > 0 && args[0] == "test":
		return slices.Insert(args, 1, "-timeout", remaining.String())
	case len(args) >= 3 && args[0] == "run" && args[1] == "./cmd/koto":
		return slices.Insert(args, 3, "-timeout", remaining.String())
	default:
		return args
	}
}

func runGo(ctx context.Context, dir string, env []string, out io.Writer, args ...string) error {
	if deadline, ok := ctx.Deadline(); ok {
		left := time.Until(deadline)
		if left <= 0 {
			return context.DeadlineExceeded
		}
		args = budgetedArgs(args, left)
	}
	return runCommand(ctx, dir, env, out, "go", args...)
}

func runCommand(ctx context.Context, dir string, env []string, out io.Writer, name string, args ...string) error {
	if _, err := fmt.Printf("RUN %s %s\n", name, strings.Join(args, " ")); err != nil {
		return err
	}
	cmd := process.Command(ctx, name, args...)
	cmd.Dir, cmd.Env, cmd.Stdout, cmd.Stderr = dir, env, out, os.Stderr
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("%s %s: %w", name, strings.Join(args, " "), process.WithContextError(ctx, err))
	}
	return nil
}
