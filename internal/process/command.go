// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package process defines subprocess handling for Koto's developer tools.
package process

import (
	"context"
	"errors"
	"fmt"
	"os/exec"
	"time"
)

// Command allows one second for inherited pipes to close after process exit
// or context cancellation. It does not terminate the process's descendants.
func Command(ctx context.Context, name string, args ...string) *exec.Cmd {
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.WaitDelay = time.Second
	return cmd
}

// WithContextError retains both the cancellation and the child exit status
// when a command fails after its context expires.
func WithContextError(ctx context.Context, err error) error {
	if cause := ctx.Err(); err != nil && cause != nil && !errors.Is(err, cause) {
		return fmt.Errorf("%w (%w)", cause, err)
	}
	return err
}
