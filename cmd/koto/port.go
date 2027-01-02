// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace"
	"code.hybscloud.com/koto/internal/verify"
)

func tracePort(ctx context.Context, p *lang.Protocol, input []byte, source, events, updates, out string) error {
	inputs := traceInputs{source}
	data, err := inputs.read(events)
	if err != nil {
		return err
	}
	var r trace.PortResult
	var proof verify.Evidence
	var tables json.RawMessage
	var digest string
	if updates == "" {
		r, err = trace.CheckPort(p, input, data)
		if err == nil {
			proof, err = verify.CheckImageSource(ctx, r.Certificate, input, data)
		}
	} else {
		spec, readErr := inputs.read(updates)
		if readErr != nil {
			return readErr
		}
		digest = verify.Digest(spec)
		r, err = trace.CheckPortUpdates(p, input, data, spec)
		if errors.Is(err, trace.ErrUpdateSpec) {
			return fmt.Errorf("%s: %w", updates, err)
		}
		if err == nil {
			tables, proof, err = verify.RenderUpdates(ctx, r.Certificate, input, data, spec)
		}
	}
	if err != nil {
		return fmt.Errorf("trace %s: %w", events, err)
	}
	if err := inputs.writeProof(out, r.Certificate); err != nil {
		return err
	}
	return writeJSON(struct {
		Format string `json:"format"`
		trace.PortResult
		SourceSHA256  string          `json:"source_sha256"`
		TraceSHA256   string          `json:"trace_sha256"`
		UpdatesSHA256 string          `json:"updates_sha256,omitempty"`
		Updates       json.RawMessage `json:"updates,omitempty"`
		Proof         verify.Evidence `json:"proof"`
	}{"koto/protocol-trace/1", r, verify.Digest(input), verify.Digest(data), digest, tables, proof})
}

func runPort(ctx context.Context, p *lang.Protocol, cmd, path, out, host, bindingPath string, data []byte, check, jsonReport bool) error {
	switch {
	case cmd == "ir" || cmd == "check" && out == "":
		image := p.Image()
		cert := p.ImageCertificate(image)
		proof, err := verify.CheckImageSource(ctx, cert, image, []byte(p.Source))
		if err != nil {
			return err
		}
		if cmd == "check" {
			if jsonReport {
				return reportPortCheck(path, data, p, proof)
			}
			result := p.Code[len(p.Code)-1]
			return reportf("checked %s: actions=%d, result type %s with ranks [0, %d), no remaining resources\n%s",
				path, len(p.Code)-1, result.Type, result.Size, hostNotice(p.GoHost))
		}
		files := []artifact{{out, image}, {out + ".proof.lean", []byte(cert)}}
		if check {
			return checkArtifacts(files)
		}
		_, err = writeImage(files, path)
		return err
	case cmd == "compile" || cmd == "check":
		raw, err := os.ReadFile(bindingPath)
		if err != nil {
			return err
		}
		binding, err := gogen.ReadPortBinding(bytes.NewReader(raw), p)
		if err != nil {
			return fmt.Errorf("binding %s: %w", bindingPath, err)
		}
		code, err := gogen.GeneratePort(p, binding)
		if err != nil {
			return err
		}
		recovered, err := gogen.RecognizePort(code, p, binding)
		if err != nil {
			return err
		}
		code, err = binding.WithHost(code)
		if err != nil {
			return err
		}
		cert := p.MachineCertificate(code, data, recovered)
		files := []artifact{{out, code}, {out + ".proof.lean", []byte(cert)}}
		typed, err := gogen.CheckPortHost(ctx, host, out, code, binding)
		if err != nil {
			return err
		}
		r := currentEvidence(data, raw, code, typed, lang.Residual{})
		r.Format = "koto/protocol-go/1"
		r.Guarantees = []string{"checked ordinal bounds and linear residual", "minimum whole-rank storage for live operands", "canonical direct Go bytes", "concrete host signatures", "one host call per attempted action", "recovered Go send and return expressions evaluate to the protocol ranks with eager uint32 arithmetic"}
		if p.HasChoices() {
			r.Guarantees = append(r.Guarantees, "least jointly permitted answers at each use of a local decision")
		}
		r.Assumptions = append(r.Assumptions, "source and schema elaboration, normalized encoding and direct Go syntax recognition", "fresh acquisition, exclusive transfers, final loan settlement and in-range committed messages")
		r.recordGoBlock()
		if cmd == "check" {
			if err := compareArtifacts(files); err != nil {
				return err
			}
			if err := r.checkProtocolReport(out+".json", cert); err != nil {
				return err
			}
		}
		r.Proof, err = verify.CheckImageSource(ctx, cert, code, data)
		if err != nil {
			return err
		}
		if cmd == "check" {
			return reportf("verified %s\n", out)
		}
		meta, err := r.CanonicalBytes()
		if err != nil {
			return err
		}
		files = append(files, artifact{out + ".json", meta})
		return writeArtifacts(files, path, bindingPath)
	}
	return fmt.Errorf("unsupported protocol command %s", cmd)
}
