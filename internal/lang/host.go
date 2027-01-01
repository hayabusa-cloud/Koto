// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	goparser "go/parser"
	"go/printer"
	"go/scanner"
	"go/token"
	"path/filepath"
	"strconv"
	"strings"
	text "text/scanner"
	"unicode/utf8"
)

const goHeader = "package koto\n"

// GoBlock retains the original spelling for diagnostics. Only Declarations
// enters the generated Go file and its host evidence.
type GoBlock struct {
	Declarations string
	open         text.Position
	input        []byte // opening brace replaced by a space, up to the closing brace
}

// sourceStart is the Koto position of the first byte of input.
func (b *GoBlock) sourceStart() token.Position {
	name := b.open.Filename
	if filepath.Ext(name) == ".kir" {
		name += " (embedded source)"
	}
	return token.Position{Filename: name, Offset: b.open.Offset, Line: b.open.Line, Column: b.open.Column}
}

// Koto counts characters in a column. Go counts bytes. Move through the
// original text by byte offset so both scanners point at the same token.
func advanceSource(at token.Position, span []byte) token.Position {
	at.Offset += len(span)
	if i := bytes.LastIndexByte(span, '\n'); i >= 0 {
		at.Line += bytes.Count(span, []byte{'\n'})
		at.Column = 1
		span = span[i+1:]
	}
	at.Column += utf8.RuneCount(span)
	return at
}

type importKey struct {
	alias string
	path  string
}

// Go can reorder aliases and requote paths. Identify both tokens of an
// import by the binding they describe, even when two aliases are identical.
func importTokens(src []byte) map[int]importKey {
	files := token.NewFileSet()
	f, err := goparser.ParseFile(files, "", append([]byte(goHeader), src...), goparser.ImportsOnly)
	if err != nil || len(f.Imports) == 0 {
		return nil
	}
	offset := func(at token.Pos) int { return files.PositionFor(at, false).Offset - len(goHeader) }
	keys := make(map[int]importKey)
	for _, spec := range f.Imports {
		path, err := strconv.Unquote(spec.Path.Value)
		if err != nil {
			continue
		}
		key := importKey{path: path}
		if spec.Name != nil {
			key.alias = spec.Name.Name
			keys[offset(spec.Name.Pos())] = key
		}
		keys[offset(spec.Path.Pos())] = key
	}
	return keys
}

// SourcePositions maps token starts in Declarations back to the author's
// source on a failed build. Match occurrences separately so formatting one
// expression cannot shift the locations of unrelated identifiers.
func (b *GoBlock) SourcePositions() map[[2]int]token.Position {
	type spelling struct {
		kind    token.Token
		text    string
		binding importKey
	}
	tokens := func(src []byte, original bool) map[spelling][]token.Position {
		imports := importTokens(src)
		file := token.NewFileSet().AddFile("", -1, len(src))
		var lex scanner.Scanner
		lex.Init(file, src, nil, scanner.ScanComments)
		items := make(map[spelling][]token.Position)
		cursor, previous := b.sourceStart(), 0
		record := func(key spelling, pos token.Position) {
			if original {
				cursor = advanceSource(cursor, src[previous:pos.Offset])
				previous, pos = pos.Offset, cursor
			}
			items[key] = append(items[key], pos)
		}
		for {
			at, tok, lit := lex.Scan()
			if tok == token.EOF {
				return items
			}
			if tok == token.SEMICOLON {
				continue
			}
			if tok == token.COMMENT {
				// Go reports an unmatched embed pattern at the argument
				// itself. Use the same directive parser as the loader.
				d, ok := ast.ParseDirective(at, lit)
				if !ok || d.Tool != "go" || d.Name != "embed" {
					continue
				}
				args, err := d.ParseArgs()
				if err != nil {
					continue
				}
				for _, arg := range args {
					record(spelling{kind: tok, text: arg.Arg}, file.PositionFor(arg.Pos, false))
				}
				continue
			}
			pos := file.PositionFor(at, false)
			key := spelling{kind: tok, text: lit}
			if imp, ok := imports[pos.Offset]; ok {
				key = spelling{kind: tok, binding: imp}
			} else if tok == token.INT || tok == token.FLOAT || tok == token.IMAG {
				// gofmt can rewrite numbers (0X10 to 0x10) but preserves
				// their order and kind. Imports cannot contain numbers.
				key.text = ""
			}
			record(key, pos)
		}
	}
	raw := tokens(b.input, true)
	positions := make(map[[2]int]token.Position)
	for key, formatted := range tokens([]byte(b.Declarations), false) {
		original := raw[key]
		if len(original) != len(formatted) {
			continue // Keep the generated location when a token was added or removed.
		}
		for i, pos := range formatted {
			positions[[2]int{pos.Line, pos.Column}] = original[i]
		}
	}
	return positions
}

// hostBlock is called only after the last Koto statement.
func (p *parser) hostBlock() {
	if p.err != nil || p.text != "go" {
		return
	}
	p.hostStart = p.s.Offset
	p.next()
	if p.text != "{" {
		p.fail("expected { after go")
		return
	}
	block := &GoBlock{open: p.s.Position}
	var body bytes.Buffer
	// Keep the brace's column so a following //line stays an ordinary comment.
	body.WriteByte(' ')
	for r := p.s.Next(); r != text.EOF; r = p.s.Next() {
		body.WriteRune(r)
	}
	p.tok, p.text = text.EOF, ""
	p.s.Position = block.open
	if p.err != nil {
		return
	}
	if err := block.scan(body.Bytes()); err != nil {
		p.err = err
		return
	}
	files := token.NewFileSet()
	src := append([]byte(goHeader), block.input...)
	f, err := goparser.ParseFile(files, block.open.Filename, src, goparser.ParseComments)
	if err != nil {
		if list, ok := err.(scanner.ErrorList); ok && len(list) > 0 {
			first := list[0]
			at := advanceSource(block.sourceStart(), block.input[:first.Pos.Offset-len(goHeader)])
			p.err = fmt.Errorf("%s: invalid Go block: %s", at, first.Msg)
			return
		}
		p.fail("invalid Go block: %v", err)
		return
	}
	if len(f.Decls) == 0 {
		p.fail("expected Go declarations")
		return
	}
	formatted, err := hostDeclarations(files, f, src)
	if err != nil {
		p.fail("invalid Go block: %v", err)
		return
	}
	decls, ok := bytes.CutPrefix(formatted, []byte(goHeader))
	if !ok {
		p.fail("build constraints belong in a separate Go file")
		return
	}
	block.Declarations = keepLineDirectives(files, f, bytes.TrimSpace(decls)) + "\n"
	p.goHost = block
}

// Use Go's lexer so braces in comments, runes and raw strings are data.
// After the closing brace only comments and whitespace may follow.
func (b *GoBlock) scan(src []byte) error {
	file := token.NewFileSet().AddFile(b.open.Filename, -1, len(src))
	var lex scanner.Scanner
	var err error
	lex.Init(file, src, func(at token.Position, msg string) {
		if err == nil {
			err = fmt.Errorf("%s: invalid Go block: %s", advanceSource(b.sourceStart(), src[:at.Offset]), msg)
		}
	}, 0)
	depth := 1
	for {
		at, tok, _ := lex.Scan()
		if err != nil {
			return err
		}
		switch tok {
		case token.LBRACE:
			depth++
		case token.RBRACE:
			depth--
			if depth == 0 {
				b.input = src[:file.Offset(at)]
				return b.checkFooter(src)
			}
		case token.EOF:
			return fmt.Errorf("%s: unclosed Go block", b.open)
		}
	}
}

// Comments after the brace follow Koto syntax. In particular, a comment
// starting with //line here cannot set a Go source position.
func (b *GoBlock) checkFooter(src []byte) error {
	end := len(b.input)
	var tail text.Scanner
	tail.Init(bytes.NewReader(src[end:]))
	var err error
	tail.Error = func(s *text.Scanner, msg string) {
		if err == nil {
			err = fmt.Errorf("%s: %s", advanceSource(b.sourceStart(), src[:end+s.Offset]), msg)
		}
	}
	tail.Next() // closing brace
	if tail.Scan() != text.EOF && err == nil {
		return fmt.Errorf("%s: the Go block must end the source", advanceSource(b.sourceStart(), src[:end+tail.Offset]))
	}
	return err
}

func hostDeclarations(files *token.FileSet, f *ast.File, src []byte) ([]byte, error) {
	// Go rewrites documentation when it reaches column one. An indented
	// declaration can reach that column only after the first Go print.
	if len(f.Comments) != 0 {
		for _, decl := range f.Decls {
			var doc *ast.CommentGroup
			switch d := decl.(type) {
			case *ast.GenDecl:
				doc = d.Doc
			case *ast.FuncDecl:
				doc = d.Doc
			}
			if doc != nil {
				return formatHostComments(files, f)
			}
		}
	}
	for _, group := range f.Comments {
		for _, c := range group.List {
			if strings.Contains(c.Text, "\n") {
				return formatHostComments(files, f)
			}
		}
	}
	// format.Node reparses its own output when sorting imports. At
	// that point an ordinary comment could already be a directive.
	if bytes.Contains(src, []byte(linePrefix)) {
		return format.Source(src)
	}
	var out bytes.Buffer
	err := format.Node(&out, files, f)
	return out.Bytes(), err
}

func formatHostComments(files *token.FileSet, f *ast.File) ([]byte, error) {
	// Use Koto's indentation for block comment margins, then let Go
	// normalize documentation before producing the final declarations.
	indented, err := printHost(files, f)
	if err != nil {
		return nil, err
	}
	formatted, err := format.Source([]byte(indented))
	if err != nil {
		return nil, err
	}
	decls, ok := bytes.CutPrefix(formatted, []byte(goHeader))
	if !ok {
		return formatted, nil // The caller diagnoses misplaced build constraints.
	}
	body, err := formatHost(keepLineDirectives(files, f, decls))
	if err != nil {
		return nil, err
	}
	return format.Source([]byte(goHeader + body))
}

func formatHost(decls string) (string, error) {
	files := token.NewFileSet()
	f, err := goparser.ParseFile(files, "", goHeader+"\n"+decls, goparser.ParseComments)
	if err != nil {
		return "", err
	}
	printed, err := printHost(files, f)
	if err != nil {
		return "", err
	}
	_, body, _ := strings.Cut(printed, "\n")
	return strings.TrimLeft(body, "\n"), nil
}

// Indent tokens with the Go printer so raw string contents stay byte-exact.
func printHost(files *token.FileSet, f *ast.File) (string, error) {
	var out bytes.Buffer
	config := printer.Config{Mode: printer.UseSpaces, Tabwidth: 2, Indent: 1}
	if err := config.Fprint(&out, files, f); err != nil {
		return "", err
	}
	return keepLineDirectives(files, f, out.Bytes()), nil
}

const linePrefix = "//line "

// Go recognizes //line only in column one. Printing a whole file can remove
// indentation, while printing inside a Koto block adds a base indent even to
// directives. Match comment tokens so raw strings and block comments stay intact.
func keepLineDirectives(files *token.FileSet, f *ast.File, printed []byte) string {
	if !bytes.Contains(printed, []byte(linePrefix)) {
		return string(printed)
	}
	active := make(map[string][]bool)
	for _, group := range f.Comments {
		for _, c := range group.List {
			if strings.HasPrefix(c.Text, linePrefix) {
				key := strings.TrimRight(c.Text, " \t")
				active[key] = append(active[key], files.PositionFor(c.Pos(), false).Column == 1)
			}
		}
	}
	file := token.NewFileSet().AddFile("", -1, len(printed))
	var lex scanner.Scanner
	lex.Init(file, printed, nil, scanner.ScanComments)
	var out strings.Builder
	start := 0
	for {
		at, tok, lit := lex.Scan()
		if tok == token.EOF {
			out.Write(printed[start:])
			return out.String()
		}
		if tok != token.COMMENT || len(active[lit]) == 0 {
			continue
		}
		directive := active[lit][0]
		active[lit] = active[lit][1:]
		pos := file.PositionFor(at, false)
		if directive == (pos.Column == 1) {
			continue
		}
		line := pos.Offset - pos.Column + 1
		out.Write(printed[start:line])
		if !directive {
			out.WriteByte('\t')
		} else if code := bytes.TrimRight(printed[line:pos.Offset], " \t"); len(code) != 0 {
			out.Write(code)
			out.WriteByte('\n')
		}
		start = pos.Offset
	}
}
