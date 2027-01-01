// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

// Start with the endpoint and record each file as it is read so saving a
// certificate cannot replace any of the inputs needed to replay it.
type traceInputs []string

func (inputs *traceInputs) read(path string) ([]byte, error) {
	if path == "" {
		return nil, nil
	}
	path = namedInput(path)
	*inputs = append(*inputs, path)
	return os.ReadFile(path)
}

func (inputs traceInputs) writeProof(path, certificate string) error {
	if path == "" {
		return nil
	}
	return writeArtifacts([]artifact{{path, []byte(certificate)}}, inputs...)
}

func checkTrace(ctx context.Context, endpoint lang.Endpoint, source []byte, sourcePath, path, admission, issuer, replacement, policyPath, editPath, proofPath string) error {
	inputs := traceInputs{sourcePath}
	data, err := inputs.read(path)
	if err != nil {
		return err
	}
	options := trace.Options{EditPath: editPath}
	if options.Admission, err = inputs.read(admission); err != nil {
		return err
	}
	if issuer == "" && replacement != "" {
		return fmt.Errorf("-next-issuer requires -issuer")
	}
	var sourceDigests []string
	for _, file := range []string{issuer, replacement} {
		if file == "" {
			continue
		}
		raw, err := inputs.read(file)
		if err != nil {
			return err
		}
		model, err := refine.ReadIssuer(refine.Source{Path: file, Data: raw})
		if err != nil {
			return fmt.Errorf("issuer %s: %w", file, err)
		}
		options.Issuers = append(options.Issuers, model)
		sourceDigests = append(sourceDigests, verify.Digest(raw))
	}
	if options.RetryPolicy, err = inputs.read(policyPath); err != nil {
		return err
	}
	if options.Edit, err = inputs.read(editPath); err != nil {
		return err
	}
	result, err := trace.Check(endpoint, data, options)
	if err != nil {
		switch {
		case errors.Is(err, trace.ErrEditSyntax):
			return err
		case errors.Is(err, trace.ErrRetryPolicy):
			return fmt.Errorf("%s: %w", policyPath, err)
		case errors.Is(err, trace.ErrAdmissionBinding):
			return fmt.Errorf("%s: %w", cmp.Or(admission, issuer), err)
		}
		return fmt.Errorf("trace %s: %w", path, err)
	}
	var image []byte
	if endpoint.Image != nil {
		image = source
	}
	var proof verify.Evidence
	var decisions struct {
		Edit        json.RawMessage `json:"edit,omitempty"`
		RetryPolicy json.RawMessage `json:"retry_policy,omitempty"`
	}
	if options.Edit != nil {
		var rendered []byte
		rendered, proof, err = verify.RenderEdit(ctx, result.Certificate, image, options.Edit, options.RetryPolicy)
		if err == nil {
			err = json.Unmarshal(rendered, &decisions)
		}
	} else if options.RetryPolicy != nil {
		decisions.RetryPolicy, proof, err = verify.RenderRetryPolicy(ctx, result.Certificate, image, options.RetryPolicy)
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
		EditSHA256      string          `json:"edit_sha256,omitempty"`
		Edit            json.RawMessage `json:"edit,omitempty"`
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
	if options.RetryPolicy != nil {
		record.PolicySHA256, record.RetryPolicy = verify.Digest(options.RetryPolicy), decisions.RetryPolicy
	}
	if options.Edit != nil {
		record.EditSHA256, record.Edit = verify.Digest(options.Edit), decisions.Edit
		record.Assumptions = append(record.Assumptions, "edit comparisons allow all branch-model replies and host events; hypothetical completions provide no settlement evidence")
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
		if options.Admission != nil {
			record.AdmissionSHA256 = verify.Digest(options.Admission)
		}
		if len(options.Issuers) == 0 {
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
	if err := inputs.writeProof(proofPath, result.Certificate); err != nil {
		return err
	}
	return writeJSON(record)
}

func traceRole(ctx context.Context, role *lang.Role, source []byte, path, events, proofPath string) error {
	inputs := traceInputs{path}
	data, err := inputs.read(events)
	if err != nil {
		return err
	}
	result, err := trace.CheckRole(role, data)
	if err != nil {
		return fmt.Errorf("trace %s: %w", events, err)
	}
	proof, err := verify.CheckImageSource(ctx, result.Certificate, source, data)
	if err != nil {
		return fmt.Errorf("trace %s: %w", events, err)
	}
	if err := inputs.writeProof(proofPath, result.Certificate); err != nil {
		return err
	}
	report := "the host reports every poll and receive value, all loans and every relevant completion in owner order"
	if result.Inventory != nil {
		report = "the host reports every poll, receive value and relevant completion in owner order"
	}
	assumptions := []string{
		"the recording starts at the role entry with no live requests",
		report,
		"request keys identify physical operations without reuse and the original owner stays reachable through settlement",
	}
	if result.Inventory != nil {
		assumptions = append(assumptions,
			"busy readings cover all physical uses at entry and after each event in the owner's history",
			"each request borrows a fixed set until its terminal completion",
			"blockers use all possible loans for this recording, including ambiguous assignments")
	}
	if result.ServiceSpan != nil {
		assumptions = append(assumptions,
			"each side preserves local order and both record the same committed releases",
			"service_span counts unit steps with concurrent private work and joint releases, excluding external waits")
	}
	if result.Frame != nil {
		assumptions = append(assumptions, "each committed send borrows the declared number of blocks and the dedicated counter counts exactly their physical returns")
	}
	return writeJSON(struct {
		Format       string           `json:"format"`
		SourceSHA256 string           `json:"source_sha256"`
		TraceSHA256  string           `json:"trace_sha256"`
		Proof        verify.Evidence  `json:"proof"`
		Execution    trace.RoleResult `json:"execution"`
		Assumptions  []string         `json:"assumptions"`
	}{"koto/role-trace/1", verify.Digest(source), verify.Digest(data), proof, result, assumptions})
}
