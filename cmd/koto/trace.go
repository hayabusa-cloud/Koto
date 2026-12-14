// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func checkTrace(ctx context.Context, endpoint lang.Endpoint, source []byte, sourcePath, path, admission, issuer, replacement, policyPath, proofPath string) error {
	if proofPath != "" && filepath.Ext(proofPath) != ".lean" {
		return fmt.Errorf("-proof requires a .lean file")
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	var contract []byte
	if admission != "" {
		contract, err = os.ReadFile(admission)
		if err != nil {
			return err
		}
	}
	if issuer == "" && replacement != "" {
		return fmt.Errorf("-next-issuer requires -issuer")
	}
	var sources []*refine.Issuer
	var sourceDigests []string
	for _, file := range []string{issuer, replacement} {
		if file == "" {
			continue
		}
		raw, err := os.ReadFile(file)
		if err != nil {
			return err
		}
		model, err := refine.ReadIssuer(refine.Source{Path: file, Data: raw})
		if err != nil {
			return fmt.Errorf("issuer %s: %w", file, err)
		}
		sources = append(sources, model)
		sourceDigests = append(sourceDigests, verify.Digest(raw))
	}
	var policy []byte
	if policyPath != "" {
		policy, err = os.ReadFile(policyPath)
		if err != nil {
			return err
		}
	}
	result, err := trace.CheckHandoff(endpoint, data, contract, sources, policy)
	if err != nil {
		return fmt.Errorf("trace %s: %w", path, err)
	}
	var image []byte
	if endpoint.Image != nil {
		image = source
	}
	var proof verify.Evidence
	var decision json.RawMessage
	if policy != nil {
		decision, proof, err = verify.RenderRetryPolicy(ctx, result.Certificate, image, policy)
	} else {
		proof, err = verify.CheckImage(ctx, result.Certificate, image)
	}
	if err != nil {
		return fmt.Errorf("trace %s: %w", path, err)
	}
	record := struct {
		Format          string          `json:"format"`
		SourceSHA256    string          `json:"source_sha256"`
		AdmissionSHA256 string          `json:"admission_sha256,omitempty"`
		IssuerSHA256    []string        `json:"issuer_sha256,omitempty"`
		TraceSHA256     string          `json:"trace_sha256"`
		PolicySHA256    string          `json:"retry_policy_sha256,omitempty"`
		RetryPolicy     json.RawMessage `json:"retry_policy,omitempty"`
		Proof           verify.Evidence `json:"proof"`
		Execution       trace.Result    `json:"execution"`
		Assumptions     []string        `json:"assumptions"`
	}{
		Format: "koto/execution/1", SourceSHA256: verify.Digest(source), TraceSHA256: verify.Digest(data),
		Proof: proof, Execution: result, IssuerSHA256: sourceDigests,
		Assumptions: []string{
			"trace starts at source entry with an empty request ledger",
			"reported events faithfully include every host action attempt, admission, and relevant completion in this prefix",
			"immutable loan declarations include every external borrower and retained callback obligation",
			"full keys identify physical requests without aliasing or reuse; terminality follows the operation contract",
			"single serialized owner; host behavior and trace encoding refine the stated models",
		},
	}
	if policy != nil {
		record.PolicySHA256, record.RetryPolicy = verify.Digest(policy), decision
	}
	if result.Fragment == "F_branch" {
		record.Format = "koto/execution/2"
		record.Assumptions = append(record.Assumptions, "successful bound Bool receive values are the actual host results; pending placeholders do not select a branch")
	}
	if result.Captures != nil {
		record.Assumptions = append(record.Assumptions,
			"capture batches faithfully report poll order, physical tokens and operation-specific more bits at the stated event counts; admissions identify their actual requests",
		)
	}
	if result.Admission != nil {
		if contract != nil {
			record.AdmissionSHA256 = verify.Digest(contract)
		}
		if len(sources) == 0 {
			record.Assumptions = append(record.Assumptions, "the independent binding covers every route to this resource incarnation and each request has its authentic class")
		} else {
			record.Assumptions = append(record.Assumptions,
				"the selected Go files cover every issuer of the protected backing; each immutable request has its authentic entry",
				"the admitted Go syntax, the host build and urex.WriteOp agree on the submitted slice; its owner holds the returned backing through its terminal",
				"the issuer sees exactly the recorded deliveries and installation, serializes each call and keeps genuine permissions for the same full key")
		}
		record.Assumptions = append(record.Assumptions,
			"sites serialize grants with durable seals for this incarnation; reports are authentic; submission requires grants for the same full key",
			"withdrawal permanently precludes submission; learning a disposition requires that withdrawal or the borrower's actual terminal")
	}
	if result.Cutover != nil {
		record.Assumptions = append(record.Assumptions,
			"workers taking over live I/O retain access to its original custodian through settlement",
			"the custodian survives worker loss and serializes grants, admissions, completions and poll effects with their recorded state",
			"a refused proposal has performed no host action",
			"worker tickets are authentic and never reused",
		)
	}
	if proofPath != "" {
		files := []artifact{{proofPath, []byte(result.Certificate)}}
		if err := writeArtifacts(files, sourcePath, path, admission, issuer, replacement, policyPath); err != nil {
			return err
		}
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	return encoder.Encode(record)
}
