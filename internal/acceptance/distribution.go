// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package acceptance

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
)

func excluded(name string) bool {
	return name == ".git" || name == ".lake" || name == ".beam"
}

// walkDistribution shares source selection between static checks and staging.
func walkDistribution(root string, visit func(string, fs.DirEntry) error) error {
	root = filepath.Clean(root)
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
	var resolved [2]string
	for i, path := range [2]string{source, target} {
		absolute, err := filepath.Abs(path)
		if err != nil {
			return err
		}
		resolved[i], err = filepath.EvalSymlinks(absolute)
		if err != nil {
			return err
		}
	}
	if relative, err := filepath.Rel(resolved[0], resolved[1]); err == nil && filepath.IsLocal(relative) {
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
