// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package paths_test

import (
	"os"
	"path/filepath"
	"testing"

	"code.hybscloud.com/koto/internal/paths"
)

func TestWorkspaceLookup(t *testing.T) {
	root := t.TempDir()
	t.Chdir(root)
	if err := os.MkdirAll("blue/sub", 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("blue/sub", "current"); err != nil {
		t.Fatal(err)
	}
	t.Setenv("TMPDIR", "current/..")
	dir, err := paths.MkdirTemp("work-")
	if err != nil {
		t.Fatal(err)
	}
	// Replay runs in another working directory and opens the original
	// argument. The writer joins the workspace with a new filename.
	argument := "current/../" + filepath.Base(dir) + "/input"
	input, err := paths.Absolute(argument)
	if err != nil {
		t.Fatal(err)
	}
	entry, err := paths.Entry(argument)
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir("blue/sub")
	name := filepath.Join(dir, "input")
	if entry != name || !filepath.IsAbs(name) {
		t.Fatalf("workspace joined %q, selected entry %q", name, entry)
	}
	if err := os.WriteFile(name, []byte("blue"), 0600); err != nil {
		t.Fatal(err)
	}
	if data, err := os.ReadFile(input); err != nil || string(data) != "blue" {
		t.Fatalf("replay input %q: %q, %v", input, data, err)
	}
}
