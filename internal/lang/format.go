// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"strings"
	"text/scanner"
)

// Format normalizes source whitespace while preserving comments and token order.
// It checks syntax only, so a draft can still have unresolved obligations.
func Format(name string, source []byte) ([]byte, error) {
	input := newParser(name, bytes.NewReader(source))
	role := input.text == "role" || input.text == "protocol"
	if input.text == "protocol" {
		if _, err := parseProtocolSyntax(input); err != nil {
			return nil, err
		}
	} else if role {
		if _, err := parseRoleSyntax(input); err != nil {
			return nil, err
		}
	} else if _, err := parseSource(name, bytes.NewReader(source)); err != nil {
		return nil, err
	}
	var s scanner.Scanner
	s.Init(bytes.NewReader(source))
	s.Mode &^= scanner.SkipComments
	var out bytes.Buffer
	out.Grow(len(source))
	newline := func() {
		if out.Len() != 0 && out.Bytes()[out.Len()-1] != '\n' {
			out.WriteByte('\n')
		}
	}
	space := func() {
		if out.Len() != 0 && out.Bytes()[out.Len()-1] != '\n' {
			out.WriteByte(' ')
		}
	}
	var previous rune
	var prevText string
	var previousInfix bool
	endLine := 0
	statementEnd := false
	indent := 0
	writeIndent := func() {
		if out.Len() == 0 || out.Bytes()[out.Len()-1] == '\n' {
			out.WriteString(strings.Repeat("  ", indent))
		}
	}
	for tok, text := scanToken(&s); tok != scanner.EOF; tok, text = scanToken(&s) {
		infix := text == "=" || text == "!=" || text == "&&" || text == "||" || text == "==" || text == "|"
		if tok == scanner.Comment {
			if s.Line > endLine {
				newline()
			} else {
				space()
			}
			writeIndent()
			out.WriteString(text)
			if strings.HasPrefix(text, "//") || strings.Contains(text, "\n") {
				newline()
			}
		} else {
			if tok == '}' {
				indent--
			}
			switch {
			case tok == '}' || previous == '{' || previous == '}' && text != "else" && tok != ';':
				newline()
			case tok == '{' || previous == '}' && text == "else":
				space()
			case statementEnd || previous == scanner.Comment && s.Line > endLine:
				newline()
			case infix || previousInfix || previous == ',' || previous == ':':
				space()
			case (previous == ')' || previous == ']') && text == "using":
				space()
			case previous == scanner.Comment || previous == scanner.Ident && (tok == scanner.Ident || tok == '!' || tok == '?' || tok == '(' && (!role || reserved(prevText) || prevText == "invariant")):
				space()
			}
			writeIndent()
			out.WriteString(text)
			statementEnd = tok == ';'
			if tok == '{' {
				indent++
			}
		}
		previous = tok
		prevText = text
		previousInfix = infix
		endLine = s.Line + strings.Count(text, "\n")
	}
	newline()
	return out.Bytes(), nil
}
