// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/verify"
)

// Use the selected distribution's compiler, which can differ from the one
// that built the validator. Matching inputs still require full target checks.
func checkExampleProofs(root string, doctor io.Reader) error {
	var selected struct {
		Toolchain string `json:"lean_toolchain"`
		Inputs    string `json:"proof_inputs_sha256"`
	}
	if err := jsoninput.ReadFields(doctor, &selected); err != nil {
		return fmt.Errorf("read koto doctor report: %w", err)
	}
	if selected.Toolchain == "" || selected.Inputs == "" {
		return errors.New("koto doctor did not identify the Lean toolchain and proof inputs")
	}
	var stale []string
	for _, name := range []string{
		"examples/branching/echo_koto.go.json",
		"examples/compiler/exchange/exchange_koto.go.json",
		"examples/framed/gate/gate_koto.go.json",
		"examples/framed/send_koto.go.json",
		"examples/lobby/away/role_koto.go.json",
		"examples/lobby/ready/role_koto.go.json",
		"examples/lobby/referee/role_koto.go.json",
		"examples/lobby/table/role_koto.go.json",
	} {
		data, err := os.ReadFile(filepath.Join(root, name))
		if errors.Is(err, os.ErrNotExist) {
			continue // Each target check requires its own files when selected.
		}
		if err != nil {
			return err
		}
		var saved struct {
			Proof verify.Evidence `json:"proof"`
		}
		if err := jsoninput.ReadFields(bytes.NewReader(data), &saved); err != nil {
			return fmt.Errorf("read %s: %w", name, err)
		}
		switch {
		case saved.Proof.Toolchain != selected.Toolchain:
			stale = append(stale, name+" (Lean toolchain changed)")
		case saved.Proof.InputsSHA256 != selected.Inputs:
			stale = append(stale, name+" (proof inputs changed)")
		}
	}
	if len(stale) != 0 {
		return fmt.Errorf("recompile the following examples with the selected distribution\n  %s", strings.Join(stale, "\n  "))
	}
	return nil
}
