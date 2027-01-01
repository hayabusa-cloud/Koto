// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package acceptance_test

import (
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/acceptance"
)

func TestDistributionSelection(t *testing.T) {
	for _, rootName := range []string{"source", ".lake"} {
		t.Run(rootName, func(t *testing.T) {
			root := filepath.Join(t.TempDir(), rootName)
			files := map[string]string{
				"README.md":              "# Start\n[Guide](sub/guide.md)\n",
				"sub/guide.md":           "# Guide\n",
				"sub/code.go":            "package example\n",
				".git":                   "gitdir: /unavailable/worktree\n",
				".lake/build/stale.lean": "stale cache\n",
				".beam/session.json":     "stale session\n",
				"sub/.git/config":        "nested metadata\n",
				"sub/.beam":              "metadata file\n",
			}
			for name, data := range files {
				path := filepath.Join(root, name)
				if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			before, err := acceptance.Static(root)
			if err != nil {
				t.Fatal(err)
			}
			target := t.TempDir()
			if err := acceptance.CopyDistribution(root, target); err != nil {
				t.Fatal(err)
			}
			var copied []string
			err = filepath.WalkDir(target, func(path string, entry fs.DirEntry, err error) error {
				if err != nil || entry.IsDir() {
					return err
				}
				relative, err := filepath.Rel(target, path)
				if err != nil {
					return err
				}
				name := filepath.ToSlash(relative)
				data, err := os.ReadFile(path)
				if err != nil {
					return err
				}
				if string(data) != files[name] {
					t.Errorf("copied bytes differ: %s", name)
				}
				copied = append(copied, name)
				return nil
			})
			if err != nil {
				t.Fatal(err)
			}
			if !slices.Equal(copied, []string{"README.md", "sub/code.go", "sub/guide.md"}) {
				t.Fatalf("unexpected distribution: %v", copied)
			}
			after, err := acceptance.Static(target)
			if err != nil || before != after || after != (acceptance.Inventory{GoFiles: 1, Documents: 2, Links: 1}) {
				t.Fatalf("static/staged mismatch: %+v, %+v; %v", before, after, err)
			}
		})
	}
}

func TestDistributionRejectsSymlink(t *testing.T) {
	root := t.TempDir()
	if err := os.WriteFile(filepath.Join(root, "README.md"), []byte("# Start\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("README.md", filepath.Join(root, "linked.md")); err != nil {
		t.Fatal(err)
	}
	if _, err := acceptance.Static(root); err == nil || !strings.Contains(err.Error(), "regular file") {
		t.Fatalf("static accepted symlink: %v", err)
	}
	if err := acceptance.CopyDistribution(root, t.TempDir()); err == nil || !strings.Contains(err.Error(), "regular file") {
		t.Fatalf("copy accepted symlink: %v", err)
	}
}

func TestDistributionRejectsExcludedLinks(t *testing.T) {
	for _, name := range []string{".git", ".lake/build/proof.md"} {
		t.Run(name, func(t *testing.T) {
			root := t.TempDir()
			if err := os.WriteFile(filepath.Join(root, "README.md"), []byte("[Excluded]("+name+")\n"), 0600); err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(root, name)
			if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(path, []byte("excluded\n"), 0600); err != nil {
				t.Fatal(err)
			}
			target := t.TempDir()
			if err := acceptance.CopyDistribution(root, target); err != nil {
				t.Fatal(err)
			}
			for _, dir := range []string{root, target} {
				if _, err := acceptance.Static(dir); err == nil || !strings.Contains(err.Error(), "not part of the distribution") {
					t.Fatalf("accepted link to excluded input in %s: %v", dir, err)
				}
			}
		})
	}
}

func TestDistributionRejectsOverlappingTarget(t *testing.T) {
	for _, name := range []string{"same", "nested", "source alias", "target alias", "target via parent"} {
		t.Run(name, func(t *testing.T) {
			parent := t.TempDir()
			root := filepath.Join(parent, "source")
			nested := filepath.Join(root, "stage")
			if err := os.MkdirAll(nested, 0700); err != nil {
				t.Fatal(err)
			}
			const contents = "# Source\n"
			if err := os.WriteFile(filepath.Join(root, "README.md"), []byte(contents), 0600); err != nil {
				t.Fatal(err)
			}
			source, target := root, nested
			switch name {
			case "same":
				target = root
			case "target via parent":
				if err := os.Symlink(nested, filepath.Join(parent, "active")); err != nil {
					t.Fatal(err)
				}
				target = parent + "/active/../stage"
			case "source alias", "target alias":
				alias := filepath.Join(parent, "alias")
				if err := os.Symlink(parent, alias); err != nil {
					t.Fatal(err)
				}
				if name == "source alias" {
					source = filepath.Join(alias, "source")
				} else {
					target = filepath.Join(alias, "source", "stage")
				}
			}
			if err := acceptance.CopyDistribution(source, target); err == nil || !strings.Contains(err.Error(), "outside source") {
				t.Fatalf("overlapping target was not rejected before copying: %v", err)
			}
			entries, err := os.ReadDir(nested)
			if err != nil || len(entries) != 0 {
				t.Fatalf("rejection populated nested stage: %v; %v", entries, err)
			}
			data, err := os.ReadFile(filepath.Join(root, "README.md"))
			if err != nil || string(data) != contents {
				t.Fatalf("rejection changed source: %q; %v", data, err)
			}
		})
	}
}

func TestDistributionSiblingTarget(t *testing.T) {
	parent := t.TempDir()
	source, target := filepath.Join(parent, "source"), filepath.Join(parent, "source-copy")
	for _, dir := range []string{source, target} {
		if err := os.Mkdir(dir, 0700); err != nil {
			t.Fatal(err)
		}
	}
	const contents = "# Source\n"
	if err := os.WriteFile(filepath.Join(source, "README.md"), []byte(contents), 0600); err != nil {
		t.Fatal(err)
	}
	if err := acceptance.CopyDistribution(source, target); err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(filepath.Join(target, "README.md"))
	if err != nil || string(data) != contents {
		t.Fatalf("sibling copy: %q; %v", data, err)
	}
}
