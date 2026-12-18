// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"slices"
	"strings"
	"text/scanner"
)

// The source image preserves the obligations. Only word reaches the target.
type portChoice struct {
	view, word *Word
	size       uint32
	table      [][][]uint32
}

func (d Data) tags() []Member {
	if d.Name == "Unit" {
		return []Member{{"()", "Unit"}}
	}
	if d.Product || slices.ContainsFunc(d.Members, func(m Member) bool { return m.Type != "Unit" }) {
		return nil
	}
	return d.Members
}

func (p *protocolChecker) tag(name string) (string, uint32) {
	switch name {
	case "()":
		return "Unit", 0
	case "false":
		return "Bool", 0
	case "true":
		return "Bool", 1
	}
	c, ok := p.ctors[name]
	if !ok || c.member.Type != "Unit" {
		p.fail("expected a tag of a payload-free sum, found %q", name)
	}
	return c.kind, c.start
}

func (p *protocolChecker) choose(e *portExpr) typedWord {
	view := p.expr(e.args[0])
	tags := p.types[view.kind].tags()
	if len(tags) == 0 {
		p.fail("choose requires a payload-free view, found %s", view.kind)
		return typedWord{}
	}
	table := make([][][]uint32, len(tags))
	var kind string
	for _, row := range e.rows {
		p.pos = row.pos
		typ, i := p.tag(row.tag)
		if typ != view.kind {
			p.fail("expected a %s view, found %q", view.kind, row.tag)
			return typedWord{}
		}
		var allowed []uint32
		for _, name := range row.offers {
			t, rank := p.tag(name)
			if kind == "" {
				kind = t
				if len(p.types[kind].tags()) == 0 {
					p.fail("expected a tag of a payload-free sum, found %q", name)
				}
			}
			if t != kind {
				p.fail("expected a %s answer, found %q", kind, name)
			}
			if p.err != nil {
				return typedWord{}
			}
			allowed = append(allowed, rank)
		}
		slices.Sort(allowed)
		table[i] = append(table[i], slices.Compact(allowed))
	}
	p.pos = e.pos
	var runs []choiceRun
	for i, rows := range table {
		if len(rows) == 0 {
			p.fail("choose is missing view %s", tags[i].Name)
			return typedWord{}
		}
		left := slices.Clone(rows[0])
		for _, row := range rows[1:] {
			left = retainAnswers(left, row)
			if len(left) == 0 {
				tag := tags[i].Name
				p.fail("no common answer for view %s\n%s", tag, choiceConflict(tag, e.rows, rows, p.types[kind].tags()))
				return typedWord{}
			}
		}
		if len(runs) == 0 || runs[len(runs)-1].answer != left[0] {
			runs = append(runs, choiceRun{uint32(i), left[0]})
		}
	}
	word := p.decision(p.lower(view.term), runs)
	// A reference occupies the size of its expansion for the expression
	// limit. It exists only while recording the source of each output.
	ref := &Word{Op: "decision", N: uint32(len(p.choices)), nodes: word.nodes}
	p.choices = append(p.choices, portChoice{view.term, word, p.types[view.kind].Size, table})
	return typedWord{kind, ref}
}

// Both lists are in declaration order. Only the scratch list may change.
func retainAnswers(left, row []uint32) []uint32 {
	common := left[:0]
	for _, a := range left {
		for len(row) > 0 && row[0] < a {
			row = row[1:]
		}
		if len(row) == 0 {
			break
		}
		if row[0] == a {
			common = append(common, a)
		}
	}
	return common
}

// The intersection is empty, so each answer has a first excluding row.
// Pick the latest such row among the surviving answers. Its witness fits
// every earlier row and every row already picked. The indices strictly
// decrease, so each listed row remains necessary in the final conflict.
func choiceConflict(tag string, source []choiceRow, rows [][]uint32, answers []Member) string {
	var positions []scanner.Position
	for _, row := range source {
		if row.tag == tag {
			positions = append(positions, row.pos)
		}
	}
	first := make([]int, len(answers))
	for i, row := range rows {
		for _, a := range row {
			if first[a] == i {
				first[a]++
			}
		}
	}
	left := make([]uint32, len(answers))
	for i := range left {
		left[i] = uint32(i)
	}
	var lines []string
	for len(left) != 0 {
		witness := left[0]
		for _, a := range left[1:] {
			if first[a] > first[witness] {
				witness = a
			}
		}
		i := first[witness]
		pos := positions[i]
		lines = append(lines, fmt.Sprintf("  %d:%d excludes %s", pos.Line, pos.Column, answers[witness].Name))
		left = retainAnswers(left, rows[i])
	}
	slices.Reverse(lines)
	return strings.Join(lines, "\n")
}

// Substitute earlier decisions once per source node. A later choice cannot
// change an earlier reference. Keep the executable graph separate from the
// normalized source while preserving shared let bindings in both.
func (p *protocolChecker) lower(term *Word) *Word {
	if term.Op == "decision" {
		return p.choices[term.N].word
	}
	if word := p.lowered[term]; word != nil {
		return word
	}
	if p.lowered == nil {
		p.lowered = make(map[*Word]*Word)
	}
	w := *term
	w.Args = slices.Clone(term.Args)
	for i, arg := range w.Args {
		w.Args[i] = p.lower(arg)
	}
	p.lowered[term] = &w
	return &w
}

type choiceRun struct{ start, answer uint32 }

// Split at a change of answer. A constant decision needs no register.
func (p *protocolChecker) decision(view *Word, runs []choiceRun) *Word {
	if len(runs) == 1 {
		return p.word("lit", runs[0].answer, 0)
	}
	mid := len(runs) / 2
	return p.word("case", runs[mid].start, 0, view, p.decision(view, runs[:mid]), p.decision(view, runs[mid:]))
}
