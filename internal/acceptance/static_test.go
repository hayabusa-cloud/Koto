// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package acceptance_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/acceptance"
)

func TestStaticDistribution(t *testing.T) {
	for _, tc := range []struct {
		name, readme, guide, want string
	}{
		{"valid", "# Start\n[Guide](guide.md#use-1)\n```text\n[not a link](missing)\n```\n", "# Use\n# Use\n", ""},
		{"linked badge", "[![Guide](https://example.org/badge.svg)](guide.md#use)", "# Use", ""},
		{"missing badge destination", "[Guide](guide.md)\n[![CLI](https://example.org/cli.svg)](missing.md)", "# Guide", "broken link missing.md"},
		{"missing badge heading", "[![Guide](badge.svg)](guide.md#missing)", "# Guide", "missing anchor guide.md#missing"},
		{"missing badge image", "[![Guide](missing.svg)](guide.md)", "# Guide", "broken link missing.svg"},
		{"badge in code", "`[![Example](missing.svg)](missing.md)` [Guide](guide.md)", "# Guide", ""},
		{"numbered heading before duplicate", "[Guide](guide.md#use-2)", "# Use\n# Use-1\n# Use\n", ""},
		{"numbered heading after duplicate", "[Guide](guide.md#use-1-1)", "# Use\n# Use\n# Use-1\n", ""},
		{"multiple occupied suffixes", "[Guide](guide.md#use-3)", "# Use\n# Use-1\n# Use-2\n# Use\n", ""},
		{"nested suffix collision", "[Guide](guide.md#use-1-2)", "# Use\n# Use\n# Use-1\n# Use-1-1\n# Use-1\n", ""},
		{"absent collision suffix", "[Guide](guide.md#use-3)", "# Use\n# Use-1\n# Use\n", "missing anchor"},
		{"custom anchor", "[Guide](guide.md#custom)", "<a name=\"custom\"></a>\n# Use\n", ""},
		{"custom anchor does not reserve a heading", "[Guide](guide.md#use-1)", "<a name=\"use\"></a>\n# Use\n", "missing anchor"},
		{"custom anchor does not reserve a suffix", "[Guide](guide.md#use-2)", "<a id=\"use-1\"></a>\n# Use\n# Use\n", "missing anchor"},
		{"missing", "[Missing](missing.md)", "# Guide", "broken link"},
		{"anchor", "[Guide](guide.md#missing)", "# Guide", "missing anchor"},
		{"escaping", "[Outside](../outside.md)", "# Guide", "escapes distribution"},
		{"absolute", "[Outside](/etc/passwd)", "# Guide", "absolute documentation link"},
		{"orphan", "# Start", "# Guide", "unreachable"},
		{"fence", "````text\n```\n", "# Guide", "unclosed code fence"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, data := range map[string]string{"README.md": tc.readme, "guide.md": tc.guide, "file.go": "package example\n", "badge.svg": "<svg/>"} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			inventory, err := acceptance.Static(dir)
			if tc.want != "" {
				if err == nil || !strings.Contains(err.Error(), tc.want) {
					t.Fatalf("wanted %q: %v", tc.want, err)
				}
			} else if err != nil || inventory.GoFiles != 1 || inventory.Documents != 2 || inventory.Links != 1 {
				t.Fatalf("unexpected inventory %+v: %v", inventory, err)
			}
		})
	}
}

func TestSourceFormatting(t *testing.T) {
	for _, tc := range []struct{ source, want string }{
		{"session none;\nreturn ();\n", ""},
		{"session none; return ();", "Koto source needs formatting"},
		{"session none;", "expected return"},
	} {
		t.Run(tc.source, func(t *testing.T) {
			root := t.TempDir()
			for name, data := range map[string]string{"README.md": "# Example\n", "source.koto": tc.source} {
				if err := os.WriteFile(filepath.Join(root, name), []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			inventory, err := acceptance.Static(root)
			if tc.want == "" {
				if err != nil || inventory.KotoFiles != 1 {
					t.Fatalf("formatted source rejected: %+v; %v", inventory, err)
				}
			} else if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected %q: %v", tc.want, err)
			}
		})
	}
}
