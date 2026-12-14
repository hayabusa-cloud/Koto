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

func exportIR(ctx context.Context, input, output string, data []byte, check bool) error {
	endpoint, role, err := readProgram(input, data)
	if err != nil {
		return err
	}
	if check {
		data, err = os.ReadFile(output)
		if err != nil {
			return err
		}
		saved, savedRole, err := readProgram(output, data)
		if err != nil {
			return err
		}
		if saved.Source != endpoint.Source {
			return fmt.Errorf("%s: embedded source differs from %s", output, input)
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
		graph = endpoint.PortableGraph(tree)
		certificate = lang.ImageCertificate(endpoint, tree, out, graph)
	}
	// Only source needs encoding. Replay the exact image the caller supplied.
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
	if endpoint.Image != nil {
		same, err := matchingInput(output, input)
		if err != nil {
			return err
		}
		if same != "" {
			files = files[1:] // The image is already in place. Publish only its proof.
		}
	}
	if err := writeArtifacts(files, input); err != nil {
		return err
	}
	fmt.Printf("exported %s: %d checked instructions\n", files[0].path, len(graph))
	return nil
}
