// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package process defines subprocess handling for Koto's developer tools.
package process

import (
	"context"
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
