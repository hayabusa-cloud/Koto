// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strconv"
	"strings"
)

// LeanName encodes a parsed identifier using ordinary Unicode character
// constructors. A fresh export checker can reduce comparisons on these names.
func LeanName(name string) string {
	var b strings.Builder
	writeLeanName(&b, name)
	return b.String()
}

func writeLeanName(b *strings.Builder, name string) {
	b.WriteString("(String.ofList [")
	var quoted [16]byte
	for i, c := range name {
		if i != 0 {
			b.WriteByte(',')
		}
		b.Write(strconv.AppendQuoteRune(quoted[:0], c))
	}
	b.WriteString("])")
}

func writeLeanExpr(b *strings.Builder, value Value) {
	switch {
	case value.choice != nil:
		c := value.choice
		b.WriteString("(.choose ")
		writeLeanExpr(b, c.test)
		b.WriteByte(' ')
		writeLeanExpr(b, c.yes)
		b.WriteByte(' ')
		writeLeanExpr(b, c.no)
	case value.Name != "":
		b.WriteString("(.var ")
		writeLeanName(b, value.Name)
	default:
		b.WriteString("(.literal ")
		b.WriteString(LeanValue(value))
	}
	b.WriteByte(')')
}

// LeanSurface encodes parsed syntax without consulting the specialized tree.
func (p Program) LeanSurface() string {
	if p.authored != nil {
		return p.authored.leanLexicalSurface(true)
	}
	if p.hasMoves() {
		return p.leanLexicalSurface(false)
	}
	var b strings.Builder
	var body func(Program)
	body = func(source Program) {
		for _, action := range source.Actions {
			switch {
			case action.Kind == "let":
				fmt.Fprintf(&b, "(.define %s ", LeanName(action.Bind))
				writeLeanExpr(&b, action.Value)
				b.WriteByte(' ')
			case action.Kind == "send":
				b.WriteString("(.send ")
				writeLeanExpr(&b, action.Value)
				b.WriteByte(' ')
			case action.Kind == "recv" && action.Bind != "":
				fmt.Fprintf(&b, "(.receive .%s %s ", strings.ToLower(string(action.Payload)), LeanName(action.Bind))
			default:
				fmt.Fprintf(&b, "(.action %s ", p.LeanAction(action))
			}
		}
		if choice := source.Choice; choice != nil {
			b.WriteString("(.branch ")
			writeLeanExpr(&b, choice.Condition)
			b.WriteByte(' ')
			body(choice.Yes)
			b.WriteByte(' ')
			body(choice.No)
			b.WriteByte(')')
		} else {
			b.WriteString("(.pure ")
			writeLeanExpr(&b, source.Result)
			b.WriteByte(')')
		}
		for range source.Actions {
			b.WriteByte(')')
		}
	}
	body(p)
	return b.String()
}

func (p Program) hasMoves() bool {
	for _, a := range p.Actions {
		if a.Kind == "move" {
			return true
		}
	}
	return p.Choice != nil && (p.Choice.Yes.hasMoves() || p.Choice.No.hasMoves())
}

// The checked Option.get makes the authored names and all scope exits part
// of each source, image, trace, link and replacement certificate.
func (p Program) leanLexicalSurface(joins bool) string {
	elaborator := "OwnedSurface"
	if joins {
		elaborator = "JoinSelection"
	}
	inputs, term := p.leanInputs(), p.leanLexicalTerm()
	if p.hasControl() {
		term = fmt.Sprintf("(Koto.Delimited.admitted %s %s (by decide)).val", inputs, term)
	}
	return fmt.Sprintf("((Koto.%s.elaborate %s %s).get (by decide))", elaborator, inputs, term)
}

func (p Program) leanInputs() string {
	var b strings.Builder
	b.WriteByte('[')
	for i, r := range p.Resources {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(&b, "(%s, .%s)", LeanName(r.Name), r.Kind)
	}
	b.WriteByte(']')
	return b.String()
}

func (p Program) leanLexicalTerm() string {
	var b strings.Builder
	var body func(Program)
	body = func(source Program) {
		for _, a := range source.Actions {
			b.WriteString("(.seq ")
			switch a.Kind {
			case "move":
				fmt.Fprintf(&b, "(.move %s %s)", LeanName(a.Bind), LeanName(a.Value.Name))
			case "release":
				fmt.Fprintf(&b, "(.release %s)", LeanName(p.resourceName(a)))
			case "send":
				b.WriteString("(.send ")
				writeLeanExpr(&b, a.Value)
				b.WriteByte(')')
			case "let":
				fmt.Fprintf(&b, "(.define %s ", LeanName(a.Bind))
				writeLeanExpr(&b, a.Value)
				b.WriteByte(')')
			case "recv":
				binder := "none"
				if a.Bind != "" {
					binder = fmt.Sprintf("(some %s)", LeanName(a.Bind))
				}
				fmt.Fprintf(&b, "(.recv .%s %s)", strings.ToLower(string(a.Payload)), binder)
			case "close":
				b.WriteString(".close")
			}
			b.WriteByte(' ')
		}
		if c := source.control; c != nil {
			fmt.Fprintf(&b, "(.%s %s ", c.kind, LeanName(c.bind))
			switch c.kind {
			case "reset":
				body(c.body)
			case "shift":
				hole := c.hole.root().kind
				if hole == "" {
					hole = Unit // unconstrained, never resumed
				}
				fmt.Fprintf(&b, "%s .%s ", LeanName(c.name), strings.ToLower(string(hole)))
				body(c.body)
			case "resume":
				fmt.Fprintf(&b, "%s ", LeanName(c.name))
				writeLeanExpr(&b, c.arg)
			}
			b.WriteByte(' ')
			body(c.next)
			b.WriteByte(')')
		} else if j := source.join; j != nil {
			b.WriteString("(.join ")
			writeLeanExpr(&b, j.condition)
			b.WriteString(" [")
			for i, f := range j.params {
				if i != 0 {
					b.WriteString(", ")
				}
				sort := "scalar"
				if f.owner() {
					sort = "owner"
				}
				fmt.Fprintf(&b, "(%s, .%s .%s)", LeanName(f.name), sort, strings.ToLower(string(f.kind)))
			}
			b.WriteByte(']')
			for _, edge := range [][]Value{j.yes, j.no} {
				b.WriteString(" [")
				for i, v := range edge {
					if i != 0 {
						b.WriteString(", ")
					}
					writeLeanExpr(&b, v)
				}
				b.WriteByte(']')
			}
			b.WriteByte(' ')
			body(j.body)
			b.WriteByte(')')
		} else if choice := source.Choice; choice != nil {
			b.WriteString("(.branch ")
			writeLeanExpr(&b, choice.Condition)
			b.WriteByte(' ')
			body(choice.Yes)
			b.WriteByte(' ')
			body(choice.No)
			b.WriteByte(')')
		} else {
			b.WriteString("(.ret ")
			writeLeanExpr(&b, source.Result)
			b.WriteByte(')')
		}
		b.WriteString(strings.Repeat(")", len(source.Actions)))
	}
	body(p)
	return b.String()
}
