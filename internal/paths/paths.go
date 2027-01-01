// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package paths preserves filesystem lookup order for command arguments.
// Cleaning a symlink followed by ".." can select a different directory.
package paths

import (
	"os"
	"path/filepath"
)

// Absolute anchors a path for replay in another working directory.
// Leave the argument itself intact, including any relative references.
func Absolute(path string) (string, error) {
	if filepath.IsAbs(path) {
		return path, nil
	}
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	dir, err = filepath.EvalSymlinks(dir)
	if err != nil {
		return "", err
	}
	return dir + string(filepath.Separator) + path, nil
}

// MkdirTemp returns an absolute workspace suitable for filepath.Join even
// when TMPDIR contains a symlink or the child process changes directories.
func MkdirTemp(pattern string) (string, error) {
	dir, err := Resolve(os.TempDir())
	if err != nil {
		return "", err
	}
	return os.MkdirTemp(dir, pattern)
}

// Resolve follows links in an existing path before comparing or joining it.
func Resolve(path string) (string, error) {
	absolute, err := Absolute(path)
	if err != nil {
		return "", err
	}
	return filepath.EvalSymlinks(absolute)
}

// Entry resolves the parent and preserves the last name. The entry itself
// may be absent, a symlink to replace, or a logical name in a Go overlay.
func Entry(path string) (string, error) {
	dir, name := filepath.Split(path)
	parent, err := Resolve(dir)
	if err != nil {
		return "", err
	}
	return filepath.Join(parent, name), nil
}
