// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"slices"
	"testing"
	"time"
)

type cancelOnOutput struct{ context.CancelFunc }

func (w cancelOnOutput) Write(p []byte) (int, error) {
	w.CancelFunc()
	return len(p), nil
}

func TestValidationCancellation(t *testing.T) {
	if os.Getenv("KOTO_TEST_VALIDATOR_CHILD") == "1" {
		fmt.Println("ready")
		time.Sleep(30 * time.Second)
		return
	}
	// Cancel only after the child starts. A command canceled before Start
	// already returns the context error without an exit status.
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	env := append(os.Environ(), "KOTO_TEST_VALIDATOR_CHILD=1")
	err := runCommand(ctx, "", env, cancelOnOutput{cancel}, os.Args[0], "-test.run=^TestValidationCancellation$")
	var exit *exec.ExitError
	if !errors.Is(err, context.Canceled) || !errors.As(err, &exit) {
		t.Fatalf("lost cancellation or child status: %v", err)
	}
}

func TestValidationBudget(t *testing.T) {
	for _, test := range []struct{ args, want []string }{
		{[]string{"test", "-race", "./..."}, []string{"test", "-timeout", "12m0s", "-race", "./..."}},
		{[]string{"run", "./cmd/koto", "check", "-host", "example"}, []string{"run", "./cmd/koto", "check", "-timeout", "12m0s", "-host", "example"}},
		{[]string{"run", "-mod=vendor", ".", "-rooms", "32"}, []string{"run", "-mod=vendor", ".", "-rooms", "32"}},
		{[]string{"vet", "./..."}, []string{"vet", "./..."}},
	} {
		if got := budgetedArgs(test.args, 12*time.Minute); !slices.Equal(got, test.want) {
			t.Errorf("got %q; want %q", got, test.want)
		}
	}
}
