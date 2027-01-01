// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"strings"
	"text/scanner"
)

// Keep the original braces and any comments after the block. Only the Go
// printer handles the declarations between them.
func (p *parser) formatInput(source []byte) ([]byte, error) {
	var err error
	switch p.text {
	case "protocol":
		_, err = parseProtocolSyntax(p)
	case "role":
		_, err = parseRoleSyntax(p)
	default:
		_, err = parseSource(p)
	}
	if block := p.goHost; block != nil {
		start := block.open.Offset + 1
		end := block.open.Offset + len(block.input)
		source = append(source[:start:start], source[end:]...)
	}
	return source, err
}

// Format normalizes Koto whitespace and uses Go formatting for host declarations.
// It checks syntax only, so a draft can still have unresolved obligations.
func Format(name string, source []byte) ([]byte, error) {
	input := newParser(name, bytes.NewReader(source))
	role := input.text == "role" || input.text == "protocol"
	source, err := input.formatInput(source)
	if err != nil {
		return nil, err
	}
	block := input.goHost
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
	var resumeName bool
	endLine := 0
	statementEnd := false
	indent := 0
	writeIndent := func() {
		if out.Len() == 0 || out.Bytes()[out.Len()-1] == '\n' {
			out.WriteString(strings.Repeat("  ", indent))
		}
	}
	for tok, text := scanToken(&s); tok != scanner.EOF; tok, text = scanToken(&s) {
		if block != nil && s.Offset == input.hostStart {
			newline()
			out.WriteByte('\n')
		}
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
			case previous == scanner.Comment || previous == scanner.Ident && (tok == scanner.Ident || tok == '!' || tok == '?' || tok == '(' && !resumeName && (!role || reserved(prevText) || prevText == "invariant" || prevText == "reduce")):
				space()
			}
			writeIndent()
			out.WriteString(text)
			statementEnd = tok == ';'
			if tok == '{' {
				indent++
				if block != nil && s.Offset == block.open.Offset {
					decls, err := formatHost(block.Declarations)
					if err != nil {
						return nil, err
					}
					newline()
					out.WriteString(decls)
				}
			}
		}
		resumeName = !role && prevText == "resume" && tok == scanner.Ident
		previous = tok
		prevText = text
		previousInfix = infix
		endLine = s.Line + strings.Count(text, "\n")
	}
	newline()
	return out.Bytes(), nil
}
