// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

type buildFlags struct {
	overlay string
	mod     string
}

// GOFLAGS uses whitespace-separated fields with optional whole-field quotes;
// quotes do not interpret escapes. The last value wins, as in cmd/go.
func parseBuildFlags(flags string) (buildFlags, error) {
	var result buildFlags
	for flags = strings.TrimLeft(flags, " \t\r\n"); flags != ""; flags = strings.TrimLeft(flags, " \t\r\n") {
		var field string
		if flags[0] == '\'' || flags[0] == '"' {
			quote := flags[0]
			end := strings.IndexByte(flags[1:], quote)
			if end < 0 {
				return result, fmt.Errorf("unterminated quote in GOFLAGS")
			}
			field, flags = flags[1:end+1], flags[end+2:]
		} else if end := strings.IndexAny(flags, " \t\r\n"); end >= 0 {
			field, flags = flags[:end], flags[end:]
		} else {
			field, flags = flags, ""
		}
		name, value, _ := strings.Cut(field, "=")
		switch name {
		case "-overlay", "--overlay":
			result.overlay = value
		case "-mod", "--mod":
			result.mod = value
		}
	}
	return result, nil
}

// BuildView resolves the module mode and source paths for one Go invocation.
type BuildView struct {
	Mod         string
	overlayFile string
	overlay     map[string]string
}

// Source returns the backing path, or the empty string for a deleted file.
func (v BuildView) Source(path string) string {
	if backing, ok := v.overlay[path]; ok {
		return backing
	}
	return path
}

// ReadBuildView interprets effective GOFLAGS relative to Go's working directory.
func ReadBuildView(dir, goflags string) (BuildView, error) {
	flags, err := parseBuildFlags(goflags)
	if err != nil {
		return BuildView{}, err
	}
	view := BuildView{Mod: flags.mod, overlay: make(map[string]string)}
	if flags.overlay == "" {
		return view, nil
	}
	// Go opens the overlay file as supplied. Cleaning a symlink followed
	// by ".." here can select a different replacement table.
	view.overlayFile = flags.overlay
	if !filepath.IsAbs(view.overlayFile) && dir != "" {
		view.overlayFile = dir + string(filepath.Separator) + view.overlayFile
	}
	data, err := os.ReadFile(view.overlayFile)
	if err != nil {
		return BuildView{}, fmt.Errorf("host overlay: %w", err)
	}
	var overlay struct{ Replace map[string]string }
	if err := json.Unmarshal(data, &overlay); err != nil {
		return BuildView{}, fmt.Errorf("host overlay: %w", err)
	}
	// Inside the table Go cleans both names relative to its working directory.
	absolute := func(path string) string {
		if filepath.IsAbs(path) {
			return filepath.Clean(path)
		}
		return filepath.Join(dir, path)
	}
	for from, to := range overlay.Replace {
		if from == "" {
			return BuildView{}, fmt.Errorf("empty path in host overlay")
		}
		from = absolute(from)
		if _, exists := view.overlay[from]; exists {
			return BuildView{}, fmt.Errorf("duplicate path %q in host overlay", from)
		}
		if to != "" {
			to = absolute(to)
		}
		view.overlay[from] = to
	}
	return view, nil
}
