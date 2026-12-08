// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"embed"
	"encoding/json"
	"fmt"
	"path/filepath"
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
		if err := json.Unmarshal(data, &build); err != nil {
			return nil, fmt.Errorf("%s: %w", record, err)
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
	ref := e.source
	if ref == "" { // Older link results identify the four original sources by digest.
		ref = key
	}
	if sourceReference(source) != sourceReference(ref) {
		return "", fmt.Errorf("manifest selects %q, link result selects %q", source, ref)
	}
	return key, nil
}
