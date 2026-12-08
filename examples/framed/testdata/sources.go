// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Snapshot the framed host and the Go package selected for its urex import.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"

	"code.hybscloud.com/koto/internal/gogen"
)

func snapshot(host, flags, dst string) error {
	view, err := gogen.ReadBuildView(host, flags)
	if err != nil {
		return err
	}
	args := []string{"list", "-json=Dir,GoFiles"}
	if view.Mod == "mod" {
		args = append(args, "-mod=readonly")
	}
	cmd := exec.Command("go", append(args, "code.hybscloud.com/urex")...)
	cmd.Dir, cmd.Stderr = host, os.Stderr
	data, err := cmd.Output()
	if err != nil {
		return err
	}
	var provider struct {
		Dir     string
		GoFiles []string
	}
	if err := json.Unmarshal(data, &provider); err != nil {
		return err
	}
	out := filepath.Join(dst, "provider")
	if err := os.Mkdir(out, 0700); err != nil {
		return err
	}
	copySource := func(from, to string) error {
		b, err := os.ReadFile(view.Source(from))
		if err != nil {
			return err
		}
		return os.WriteFile(to, b, 0600)
	}
	for _, name := range provider.GoFiles {
		if err := copySource(filepath.Join(provider.Dir, name), filepath.Join(out, name)); err != nil {
			return err
		}
	}
	return copySource(filepath.Join(host, "host.go"), filepath.Join(dst, "host.go"))
}

func main() {
	if len(os.Args) != 4 {
		fmt.Fprintln(os.Stderr, "usage: sources HOST-DIRECTORY GOFLAGS OUTPUT-DIRECTORY")
		os.Exit(2)
	}
	if err := snapshot(os.Args[1], os.Args[2], os.Args[3]); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
