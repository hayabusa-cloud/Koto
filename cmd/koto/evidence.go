// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"os"
	"slices"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

type evidence struct {
	raw           []byte
	Format        string             `json:"format"`
	SourceSHA256  string             `json:"source_sha256"`
	BindingSHA256 string             `json:"binding_sha256"`
	TargetSHA256  string             `json:"target_sha256"`
	Proof         verify.Evidence    `json:"proof"`
	Host          gogen.HostEvidence `json:"host_typing"`
	Residual      lang.Residual      `json:"residual"`
	Guarantees    []string           `json:"checked"`
	Assumptions   []string           `json:"assumptions"`
}

func currentEvidence(source, binding, target []byte, host gogen.HostEvidence, residual lang.Residual) evidence {
	return evidence{
		Format: "koto/F_seq/1", SourceSHA256: verify.Digest(source), BindingSHA256: verify.Digest(binding), TargetSHA256: verify.Digest(target),
		Host: host, Residual: residual,
		Guarantees:  []string{"source typing and residual obligations", "flat target image", "abstract machine preservation", "conditional polling bound in the checked model", "direct Go control skeleton", "concrete Go host signatures"},
		Assumptions: []string{"host methods refine the action contracts", "single owner; no copying after use or concurrent polling", "same host and resource identities across polls", "Go compiler and target recognizer correspondence"},
	}
}

func readEvidence(path string) (evidence, error) {
	var record evidence
	data, err := os.ReadFile(path)
	if err != nil {
		return record, err
	}
	d := json.NewDecoder(bytes.NewReader(data))
	d.DisallowUnknownFields()
	if err := d.Decode(&record); err != nil {
		return record, fmt.Errorf("evidence %s: %w", path, err)
	}
	var extra any
	if err := d.Decode(&extra); err != io.EOF {
		return record, fmt.Errorf("evidence %s must contain one JSON object", path)
	}
	record.raw = data
	return record, nil
}

func (record evidence) bytes() ([]byte, error) {
	data, err := json.MarshalIndent(record, "", "  ")
	if err != nil {
		return nil, err
	}
	return append(data, '\n'), nil
}

func (got evidence) matches(want evidence) error {
	var changed string
	switch {
	case got.Format != want.Format:
		changed = "format"
	case got.SourceSHA256 != want.SourceSHA256:
		changed = "source"
	case got.BindingSHA256 != want.BindingSHA256:
		changed = "binding"
	case got.TargetSHA256 != want.TargetSHA256:
		changed = "target"
	case got.Proof != want.Proof:
		changed = "proof inputs or certificate"
	case got.Host.GOOS != want.Host.GOOS || got.Host.GOARCH != want.Host.GOARCH:
		return fmt.Errorf("evidence mismatch: saved Go target %s/%s differs from current target %s/%s (check GOOS and GOARCH before recompiling)",
			got.Host.GOOS, got.Host.GOARCH, want.Host.GOOS, want.Host.GOARCH)
	case !maps.Equal(got.Host.Embedded, want.Host.Embedded) || !maps.Equal(got.Host.EmbeddedOutputs, want.Host.EmbeddedOutputs):
		changed = "embedded host inputs"
	case got.Host.Package != want.Host.Package || !maps.Equal(got.Host.Methods, want.Host.Methods) || !maps.Equal(got.Host.Sources, want.Host.Sources):
		changed = "host inputs or signatures"
	case got.Residual.HasSession != want.Residual.HasSession || !slices.Equal(got.Residual.Resources, want.Residual.Resources) || !slices.Equal(got.Residual.Session, want.Residual.Session):
		changed = "residual obligations"
	case !slices.Equal(got.Guarantees, want.Guarantees):
		changed = "checked claims"
	case !slices.Equal(got.Assumptions, want.Assumptions):
		changed = "assumptions"
	}
	if changed != "" {
		return fmt.Errorf("evidence mismatch: %s changed; recompile to produce current evidence", changed)
	}
	for _, role := range want.Host.EmbeddedOutputs {
		if role != "report" {
			continue
		}
		data, err := want.bytes()
		if err != nil {
			return err
		}
		if !bytes.Equal(data, got.raw) {
			return fmt.Errorf("embedded compilation report differs from its canonical bytes")
		}
		break
	}
	return nil
}
