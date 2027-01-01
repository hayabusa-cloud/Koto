// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package acceptance checks the standalone source distribution.
package acceptance

import (
	"bytes"
	"fmt"
	"go/format"
	"io/fs"
	"net/url"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"unicode"

	"code.hybscloud.com/koto/internal/lang"
)

type Inventory struct {
	GoFiles, KotoFiles, Documents, Links int
}

// Static checks Go/Koto formatting and the repository's inline Markdown links,
// heading anchors, and document reachability. It does not check external URLs.
func Static(root string) (Inventory, error) {
	var count Inventory
	root, err := distributionRoot(root)
	if err != nil {
		return count, err
	}
	contents := make(map[string]string)
	anchorsByPath := make(map[string]map[string]bool)
	selected := make(map[string]bool)
	var documents []string
	err = walkDistribution(root, func(path string, entry fs.DirEntry) error {
		selected[path] = true
		if entry.IsDir() {
			return nil
		}
		ext := filepath.Ext(path)
		if ext != ".go" && ext != ".koto" && ext != ".md" {
			return nil
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if ext == ".go" {
			formatted, err := format.Source(data)
			if err != nil {
				return fmt.Errorf("format %s: %w", path, err)
			}
			if !bytes.Equal(data, formatted) {
				return fmt.Errorf("Go source needs gofmt: %s", path)
			}
			count.GoFiles++
		} else if ext == ".koto" {
			formatted, err := lang.Format(path, data)
			if err != nil {
				return err
			}
			if !bytes.Equal(data, formatted) {
				return fmt.Errorf("Koto source needs formatting: %s", path)
			}
			count.KotoFiles++
		} else {
			contents[path] = string(data)
			anchorsByPath[path] = anchors(contents[path])
			documents = append(documents, path)
			count.Documents++
		}
		return nil
	})
	if err != nil {
		return count, err
	}
	start := filepath.Join(root, "README.md")
	if _, exists := contents[start]; !exists {
		return count, fmt.Errorf("distribution is missing README.md")
	}
	edges := make(map[string][]string)
	for _, path := range documents {
		var fence string
		for number, line := range strings.Split(contents[path], "\n") {
			if fenced(line, &fence) {
				continue
			}
			for _, link := range inlineLinks(line) {
				u, err := url.Parse(strings.Trim(link, "<>"))
				if err != nil {
					return count, fmt.Errorf("%s:%d: %w", path, number+1, err)
				}
				if u.Scheme != "" || u.Host != "" {
					continue
				}
				count.Links++
				target := path
				if u.Path != "" {
					if filepath.IsAbs(filepath.FromSlash(u.Path)) {
						return count, fmt.Errorf("%s:%d: absolute documentation link %s", path, number+1, link)
					}
					target = filepath.Join(filepath.Dir(path), filepath.FromSlash(u.Path))
				}
				relative, err := filepath.Rel(root, target)
				if err != nil || !filepath.IsLocal(relative) {
					return count, fmt.Errorf("%s:%d: link escapes distribution: %s", path, number+1, link)
				}
				if !selected[target] {
					return count, fmt.Errorf("%s:%d: broken link %s: target is not part of the distribution", path, number+1, link)
				}
				if u.Fragment != "" && filepath.Ext(target) == ".md" && !anchorsByPath[target][u.Fragment] {
					return count, fmt.Errorf("%s:%d: missing anchor %s", path, number+1, link)
				}
				edges[path] = append(edges[path], target)
			}
		}
		if fence != "" {
			return count, fmt.Errorf("unclosed code fence in %s", path)
		}
	}
	seen := map[string]bool{start: true}
	queue := []string{start}
	for len(queue) > 0 {
		path := queue[0]
		queue = queue[1:]
		for _, next := range edges[path] {
			if !seen[next] {
				seen[next] = true
				queue = append(queue, next)
			}
		}
	}
	for _, path := range documents {
		if !seen[path] {
			return count, fmt.Errorf("documentation is unreachable from README.md: %s", path)
		}
	}
	return count, nil
}

var linkToken = regexp.MustCompile(`\[|\](?:\(([^\s)]+)(?:\s+"[^"]*")?\))?`)
var inlineCode = regexp.MustCompile("`+[^`]*`+")
var heading = regexp.MustCompile(`^#{1,6}\s+(.+?)\s*#*\s*$`)
var explicitAnchor = regexp.MustCompile(`(?:id|name)="([^"]+)"`)

// In [![label](image)](page), both the image and the page are destinations.
func inlineLinks(line string) []string {
	if !strings.Contains(line, "](") {
		return nil
	}
	var links []string
	depth := 0
	for _, token := range linkToken.FindAllStringSubmatch(inlineCode.ReplaceAllString(line, " "), -1) {
		if token[0] == "[" {
			depth++
		} else if depth > 0 {
			depth--
			if token[1] != "" {
				links = append(links, token[1])
			}
		}
	}
	return links
}

func fenced(line string, fence *string) bool {
	trimmed := strings.TrimSpace(line)
	if *fence != "" {
		if strings.HasPrefix(trimmed, *fence) && strings.Trim(trimmed, string((*fence)[0])+" \t") == "" {
			*fence = ""
		}
		return true
	}
	if strings.HasPrefix(trimmed, "```") || strings.HasPrefix(trimmed, "~~~") {
		end := 0
		for end < len(trimmed) && trimmed[end] == trimmed[0] {
			end++
		}
		*fence = trimmed[:end]
		return true
	}
	return false
}

func anchors(text string) map[string]bool {
	result, used := make(map[string]bool), make(map[string]int)
	var fence string
	for line := range strings.SplitSeq(text, "\n") {
		if fenced(line, &fence) {
			continue
		}
		for _, match := range explicitAnchor.FindAllStringSubmatch(line, -1) {
			result[match[1]] = true
		}
		match := heading.FindStringSubmatch(line)
		if match == nil {
			continue
		}
		slug := strings.Map(func(r rune) rune {
			switch {
			case unicode.IsLetter(r), unicode.IsNumber(r), unicode.IsMark(r), r == '-', r == '_':
				return unicode.ToLower(r)
			case unicode.IsSpace(r):
				return '-'
			default:
				return -1
			}
		}, match[1])
		key := slug
		// Reserve generated suffixes too; custom anchors do not affect numbering.
		for used[key] != 0 {
			key = fmt.Sprintf("%s-%d", slug, used[slug])
			used[slug]++
		}
		used[key] = 1
		result[key] = true
	}
	return result
}
