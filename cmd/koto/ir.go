// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"fmt"
	"os"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func exportIR(ctx context.Context, input, output string, data []byte, check, compact bool) error {
	endpoint, role, err := lang.ReadProgram(input, data)
	if err != nil {
		return err
	}
	if compact {
		if role == nil {
			return fmt.Errorf("-compact requires a recurring role")
		}
		if packed := role.Compact(); packed != role {
			role = packed
			endpoint.Image = nil // Encode the new layout even for an image input.
		}
	}
	if check {
		data, err = os.ReadFile(output)
		if err != nil {
			return err
		}
		saved, savedRole, err := lang.ReadProgram(output, data)
		if err != nil {
			return err
		}
		if saved.Source != endpoint.Source {
			return fmt.Errorf("%s: embedded source differs from %s", output, input)
		}
		if compact && (savedRole == nil || !lang.SameGraph(savedRole.Code, role.Code)) {
			return fmt.Errorf("%s: expected the compact layout of %s", output, input)
		}
		if endpoint.Image != nil && !lang.SameGraph(saved.Image, endpoint.Image) {
			return fmt.Errorf("%s: instruction layout differs from %s", output, input)
		}
		endpoint, role = saved, savedRole
	}

	var graph []lang.Instruction
	var certificate string
	if role != nil {
		graph = role.Code
		certificate = role.Certificate(graph, true, false)
	} else {
		tree, out, err := endpoint.Elaborate()
		if err != nil {
			return err
		}
		graph = endpoint.Graph(tree)
		certificate = lang.ImageCertificate(endpoint, tree, out, graph)
	}
	// Preserve the exact input bytes unless the caller requested a new layout.
	if endpoint.Image == nil {
		data = lang.EncodeImage(endpoint.Source, graph)
	}
	if _, err := verify.CheckImageSource(ctx, certificate, data, []byte(endpoint.Source)); err != nil {
		return err
	}
	files := []artifact{{output, data}, {output + ".proof.lean", []byte(certificate)}}
	if check {
		return checkArtifacts(files)
	}
	written, err := writeImage(files, input)
	if err != nil {
		return err
	}
	return reportf("exported %s: %d checked instructions\n", written, len(graph))
}

// In place, publish only the proof. A redirected input can start partway
// through the file, so compare the entire image before reusing it.
func writeImage(files []artifact, input string) (string, error) {
	same, err := matchingInput(files[0].path, input)
	if err != nil {
		return "", err
	}
	if same != "" {
		if err := compareArtifacts(files[:1]); err != nil {
			return "", fmt.Errorf("output %q would overwrite input %q: %w", files[0].path, same, err)
		}
		files = files[1:]
	}
	return files[0].path, writeArtifacts(files, input)
}
