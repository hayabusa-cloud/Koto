// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"embed"
	"fmt"
	"path/filepath"

	"code.hybscloud.com/koto/examples/lobby/internal/input"
)

//go:embed */role_koto.go.json
var compiledEvidence embed.FS

// The compiler records the source digest beside each generated machine.
func installedSources() (map[string]string, error) {
	dirs, err := compiledEvidence.ReadDir(".")
	if err != nil {
		return nil, err
	}
	installed := make(map[string]string, len(dirs))
	for _, dir := range dirs {
		record := dir.Name() + "/role_koto.go.json"
		data, err := compiledEvidence.ReadFile(record)
		if err != nil {
			return nil, err
		}
		var build struct {
			SourceSHA256 string `json:"source_sha256"`
		}
		if err := input.Decode(record, data, &build); err != nil {
			return nil, err
		}
		if build.SourceSHA256 == "" || installed[build.SourceSHA256] != "" {
			return nil, fmt.Errorf("%s: missing or duplicate installed source digest", record)
		}
		installed[build.SourceSHA256] = dir.Name() + "/role.koto"
	}
	return installed, nil
}

// The linker joins relative references to the manifest directory. It opens
// absolute paths as supplied, including any traversal through a symlink.
func sourceReference(source string) string {
	if filepath.IsAbs(source) {
		return source
	}
	return filepath.ToSlash(filepath.Clean(source))
}

func (e expected) machineSource(source string, installed map[string]string) (string, error) {
	key, ok := installed[e.sourceSHA256]
	if !ok {
		return "", fmt.Errorf("no installed machine for source %q with checked SHA-256 %q", source, e.sourceSHA256)
	}
	if e.source == "" {
		return "", fmt.Errorf("missing source in link result for %q; rerun koto link", source)
	}
	if sourceReference(source) != sourceReference(e.source) {
		return "", fmt.Errorf("manifest selects %q, link result selects %q", source, e.source)
	}
	return key, nil
}
