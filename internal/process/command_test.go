// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package process_test

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"code.hybscloud.com/koto/internal/process"
)

func helperCommand(ctx context.Context, mode, dir string) *exec.Cmd {
	cmd := process.Command(ctx, os.Args[0], "-test.run=^TestCommandHelper$")
	cmd.Env = append(os.Environ(), "KOTO_TEST_PROCESS="+mode, "KOTO_TEST_PROCESS_DIR="+dir, "GORACE=atexit_sleep_ms=0")
	return cmd
}

func TestCommandExit(t *testing.T) {
	for _, mode := range []string{"success", "failure"} {
		t.Run(mode, func(t *testing.T) {
			output, err := helperCommand(t.Context(), mode, "").CombinedOutput()
			if string(output) != "output\ndiagnostic\n" {
				t.Fatalf("unexpected output: %q", output)
			}
			if mode == "success" {
				if err != nil {
					t.Fatal(err)
				}
			} else {
				var exit *exec.ExitError
				if !errors.As(err, &exit) || exit.ExitCode() != 7 {
					t.Fatalf("expected exit 7, got %v", err)
				}
			}
		})
	}
}

func TestCommandCanceledBeforeStart(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	output, err := helperCommand(ctx, "success", "").CombinedOutput()
	if !errors.Is(err, context.Canceled) || len(output) != 0 {
		t.Fatalf("canceled command ran: %v, %q", err, output)
	}
}

func TestCommandDeadline(t *testing.T) {
	ctx, cancel := context.WithDeadline(t.Context(), time.Unix(0, 0))
	defer cancel()
	failure := errors.New("unsuccessful exit")
	err := process.WithContextError(ctx, failure)
	if !errors.Is(err, context.DeadlineExceeded) || !errors.Is(err, failure) {
		t.Fatalf("lost deadline or exit: %v", err)
	}
	if process.WithContextError(ctx, err) != err || process.WithContextError(ctx, nil) != nil ||
		process.WithContextError(t.Context(), failure) != failure {
		t.Fatal("changed an existing deadline, success or ordinary failure")
	}
}

func TestCommandInheritedPipes(t *testing.T) {
	for _, mode := range []string{"exit", "cancel"} {
		t.Run(mode, func(t *testing.T) {
			dir := t.TempDir()
			ctx, cancel := context.WithCancel(t.Context())
			cmd := helperCommand(ctx, mode, dir)
			var output []byte
			var err error
			done := make(chan struct{})
			go func() {
				output, err = cmd.CombinedOutput()
				close(done)
			}()
			t.Cleanup(func() {
				// Release the pipe holder even when the command fails the bound.
				if err := os.WriteFile(filepath.Join(dir, "release"), nil, 0600); err != nil {
					t.Error(err)
				}
				cancel()
				select {
				case <-done:
				case <-time.After(5 * time.Second):
					t.Error("command did not finish after releasing its pipes")
				}
				awaitFile(t, filepath.Join(dir, "stopped"))
			})
			awaitFile(t, filepath.Join(dir, "ready"))
			if mode == "cancel" {
				cancel()
			}
			select {
			case <-done:
			case <-time.After(4 * time.Second):
				t.Fatal("command still waits on inherited output pipes")
			}
			if mode == "exit" && !errors.Is(err, exec.ErrWaitDelay) {
				t.Fatalf("expected inherited-pipe error, got %v", err)
			}
			if mode == "cancel" && err == nil {
				t.Fatal("canceled command succeeded")
			}
			if !strings.Contains(string(output), "output\ndiagnostic\n") {
				t.Fatalf("lost captured output: %q", output)
			}
		})
	}
}

func awaitFile(t *testing.T, path string) {
	t.Helper()
	deadline := time.NewTimer(5 * time.Second)
	defer deadline.Stop()
	tick := time.NewTicker(10 * time.Millisecond)
	defer tick.Stop()
	for {
		if _, err := os.Stat(path); err == nil {
			return
		} else if !errors.Is(err, os.ErrNotExist) {
			t.Fatal(err)
		}
		select {
		case <-tick.C:
		case <-deadline.C:
			t.Fatalf("helper did not create %s", filepath.Base(path))
		}
	}
}

// TestCommandHelper runs in a separate process when selected by helperCommand.
func TestCommandHelper(t *testing.T) {
	mode := os.Getenv("KOTO_TEST_PROCESS")
	if mode == "" {
		return
	}
	dir := os.Getenv("KOTO_TEST_PROCESS_DIR")
	switch mode {
	case "exit", "cancel":
		child := helperCommand(t.Context(), "hold", dir)
		child.Stdout, child.Stderr = os.Stdout, os.Stderr
		if err := child.Start(); err != nil {
			t.Fatal(err)
		}
		if mode == "cancel" {
			if err := child.Wait(); err != nil {
				t.Fatal(err)
			}
		}
	case "hold":
		fmt.Println("output")
		fmt.Fprintln(os.Stderr, "diagnostic")
		if err := os.WriteFile(filepath.Join(dir, "ready"), nil, 0600); err != nil {
			t.Fatal(err)
		}
		awaitFile(t, filepath.Join(dir, "release"))
		if err := os.WriteFile(filepath.Join(dir, "stopped"), nil, 0600); err != nil {
			t.Fatal(err)
		}
	case "success", "failure":
		fmt.Println("output")
		fmt.Fprintln(os.Stderr, "diagnostic")
		if mode == "failure" {
			os.Exit(7)
		}
	default:
		t.Fatalf("unknown helper mode %q", mode)
	}
	os.Exit(0)
}
