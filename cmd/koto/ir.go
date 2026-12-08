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

func endpointIR(ctx context.Context, input lang.Endpoint, inputPath, output string, check bool) error {
	endpoint := input
	var image []byte
	if check {
		data, err := os.ReadFile(output)
		if err != nil {
			return err
		}
		saved, err := lang.ReadEndpoint(output, data)
		if err != nil {
			return err
		}
		if saved.Source != input.Source {
			return fmt.Errorf("%s: embedded source differs from %s", output, inputPath)
		}
		if input.Image != nil && !lang.SameGraph(saved.Image, input.Image) {
			return fmt.Errorf("%s: instruction layout differs from %s", output, inputPath)
		}
		endpoint, image = saved, data
	}
	tree, out, err := endpoint.Elaborate()
	if err != nil {
		return err
	}
	graph := endpoint.Image
	if graph == nil {
		graph = tree.Compact()
	}
	if !check {
		image = lang.EncodeImage(endpoint.Source, graph)
	}
	certificate := lang.ImageCertificate(endpoint, tree, out, graph)
	if _, err := verify.CheckImageSource(ctx, certificate, image, []byte(input.Source)); err != nil {
		return err
	}
	files := []artifact{{output, image}, {output + ".proof.lean", []byte(certificate)}}
	if check {
		return checkArtifacts(files)
	}
	if err := writeArtifacts(files); err != nil {
		return err
	}
	fmt.Printf("exported %s: %d checked instructions\n", output, len(graph))
	return nil
}
