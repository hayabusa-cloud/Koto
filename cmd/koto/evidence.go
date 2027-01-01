// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"os"
	"slices"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/jsoninput"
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
	data, err := os.ReadFile(path)
	if err != nil {
		return evidence{}, err
	}
	return decodeEvidence(path, data)
}

func decodeEvidence(path string, data []byte) (evidence, error) {
	var record evidence
	if err := jsoninput.Read(bytes.NewReader(data), &record); err != nil {
		return record, fmt.Errorf("evidence %s: %w", path, err)
	}
	record.raw = data
	return record, nil
}

// A default rebuild may change the source, binding or compiler. Compare the
// previous outputs with their own record before replacing any of them.
func checkRecordedPair(target string) error {
	record, err := readEvidence(target + ".json")
	if errors.Is(err, os.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	for _, file := range []struct{ path, digest string }{
		{target, record.TargetSHA256},
		{target + ".proof.lean", record.Proof.CertificateSHA256},
	} {
		data, err := os.ReadFile(file.path)
		if err != nil {
			return err
		}
		if verify.Digest(data) != file.digest {
			return fmt.Errorf("%s differs from the saved host record", file.path)
		}
	}
	return nil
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
	case got.Proof.Toolchain != want.Proof.Toolchain:
		changed = "Lean toolchain"
	case got.Proof.InputsSHA256 != want.Proof.InputsSHA256:
		changed = "proof inputs"
	case got.Proof.CertificateSHA256 != want.Proof.CertificateSHA256:
		changed = "certificate digest"
	case got.Host.GOOS != want.Host.GOOS || got.Host.GOARCH != want.Host.GOARCH:
		return fmt.Errorf("evidence mismatch: saved Go target %s/%s differs from current target %s/%s (check GOOS and GOARCH before recompiling)",
			got.Host.GOOS, got.Host.GOARCH, want.Host.GOOS, want.Host.GOARCH)
	case !maps.Equal(got.Host.Embedded, want.Host.Embedded):
		return hostMismatch("embedded_sha256", got.Host.Embedded, want.Host.Embedded)
	case !maps.Equal(got.Host.EmbeddedOutputs, want.Host.EmbeddedOutputs):
		return hostMismatch("embedded_outputs", got.Host.EmbeddedOutputs, want.Host.EmbeddedOutputs)
	case got.Host.Package != want.Host.Package:
		changed = "host package"
	case got.Host.GoBlock != want.Host.GoBlock:
		changed = "embedded Go block"
	case !maps.Equal(got.Host.Methods, want.Host.Methods):
		return hostMismatch("methods", got.Host.Methods, want.Host.Methods)
	case !maps.Equal(got.Host.Sources, want.Host.Sources):
		return hostMismatch("source_sha256", got.Host.Sources, want.Host.Sources)
	case got.Residual.HasSession != want.Residual.HasSession || !slices.Equal(got.Residual.Resources, want.Residual.Resources) || !slices.Equal(got.Residual.Session, want.Residual.Session):
		changed = "residual obligations"
	case !slices.Equal(got.Guarantees, want.Guarantees):
		changed = "checked claims"
	case !slices.Equal(got.Assumptions, want.Assumptions):
		changed = "assumptions"
	}
	if changed != "" {
		return evidenceMismatch(changed + " changed")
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

func evidenceMismatch(detail string) error {
	return fmt.Errorf("evidence mismatch: %s\n  Restore the recorded inputs or recompile if the change was intentional", detail)
}

// The maps differ. Pick the first differing key in lexical order without
// sorting a possibly large asset list or printing file contents.
func hostMismatch(field string, saved, current map[string]string) error {
	var key, reason string
	for name, old := range saved {
		if reason != "" && name >= key {
			continue
		}
		if now, ok := current[name]; !ok {
			key, reason = name, "appears only in the saved report"
		} else if now != old {
			key, reason = name, "differs"
		}
	}
	for name := range current {
		if _, ok := saved[name]; !ok && (reason == "" || name < key) {
			key, reason = name, "appears only in the current build"
		}
	}
	return evidenceMismatch(fmt.Sprintf("host_typing.%s[%q] %s", field, key, reason))
}

// A protocol requires canonical report bytes. Field comparisons explain a
// mismatch but cannot authorize an alternative encoding.
func (want evidence) checkProtocolReport(path, certificate string) error {
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	want.Proof, err = verify.Identity(certificate)
	if err != nil {
		return err
	}
	canonical, err := want.bytes()
	if err != nil {
		return err
	}
	if bytes.Equal(data, canonical) {
		return nil
	}
	saved, err := decodeEvidence(path, data)
	if err != nil {
		return err
	}
	if err := saved.matches(want); err != nil {
		return err
	}
	return fmt.Errorf("%s differs from the checked projection", path)
}

func (r *evidence) recordGoBlock() {
	if r.Host.GoBlock != "" {
		r.Guarantees = append(r.Guarantees, "authored Go declarations included and type-checked with the machine")
		r.Assumptions = append(r.Assumptions, "the Go block implements its host contracts and respects machine ownership")
	}
}
