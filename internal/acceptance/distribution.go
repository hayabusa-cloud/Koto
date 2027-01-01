// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package acceptance

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto/internal/paths"
)

func excluded(name string) bool {
	return name == ".git" || name == ".lake" || name == ".beam"
}

// Preserve the root entry for WalkDir's symlink check, even with a trailing slash.
func distributionRoot(root string) (string, error) {
	if trimmed := strings.TrimRight(root, string(filepath.Separator)); trimmed != "" {
		root = trimmed
	}
	return paths.Entry(root)
}

// walkDistribution shares source selection between static checks and staging.
func walkDistribution(root string, visit func(string, fs.DirEntry) error) error {
	return filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if path != root && excluded(entry.Name()) {
			if entry.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if !entry.IsDir() && !entry.Type().IsRegular() {
			return fmt.Errorf("distribution entry must be a regular file: %s", path)
		}
		if path == root && !entry.IsDir() {
			return fmt.Errorf("distribution root must be a directory: %s", root)
		}
		return visit(path, entry)
	})
}

// CopyDistribution copies regular source files without repository or proof-cache
// metadata. The caller supplies an existing empty target directory outside source.
func CopyDistribution(source, target string) error {
	source, err := distributionRoot(source)
	if err != nil {
		return err
	}
	target, err = paths.Resolve(target)
	if err != nil {
		return err
	}
	if relative, err := filepath.Rel(source, target); err == nil && filepath.IsLocal(relative) {
		return fmt.Errorf("staging directory must be outside source: %s; set TMPDIR outside the distribution", target)
	}
	return walkDistribution(source, func(path string, entry fs.DirEntry) error {
		relative, err := filepath.Rel(source, path)
		if err != nil {
			return err
		}
		if entry.IsDir() {
			return os.MkdirAll(filepath.Join(target, relative), 0700)
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(target, relative), data, 0600)
	})
}
