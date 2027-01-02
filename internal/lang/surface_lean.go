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

// Require successful elaboration of every authored name and scope exit.
func (p Program) leanLexicalSurface(joins bool) string {
	elaborator := "OwnedSurface"
	if joins {
		elaborator = "JoinSelection"
	}
	inputs, term := p.leanInputs(), p.leanLexicalTerm()
	expansion := fmt.Sprintf("(Koto.%s.elaborate %s %s)", elaborator, inputs, term)
	if p.hasControl() {
		expansion = fmt.Sprintf("((Koto.Delimited.expand %s %s).bind (Koto.%s.elaborate %s))", inputs, term, elaborator, inputs)
	}
	return "(Koto.FiniteText.checked " + expansion + " (by decide))"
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

func (p Program) leanResourceNames() string {
	names := make([]string, len(p.Resources))
	for i, r := range p.Resources {
		names[i] = LeanName(r.Name)
	}
	return "[" + strings.Join(names, ", ") + "]"
}

func (p Program) hostOffset() string {
	if p.GoHost == nil {
		return "none"
	}
	return fmt.Sprintf("(some %d)", p.GoHost.open.Offset)
}

func (c *control) holeType() string {
	if c.hole.root().kind == Bool {
		return ".bool"
	}
	return ".unit" // Also covers an unconstrained, unused hole.
}

// A shift's input type comes from unification. Supply only the proposed
// types, in source order. Lean resolves the binders and checks each use.
func (p Program) holeTypes(types []string) []string {
	switch {
	case p.control != nil:
		c := p.control
		if c.kind == "shift" {
			types = append(types, c.holeType())
		}
		return c.next.holeTypes(c.body.holeTypes(types))
	case p.join != nil:
		return p.join.body.holeTypes(types)
	case p.Choice != nil:
		return p.Choice.No.holeTypes(p.Choice.Yes.holeTypes(types))
	}
	return types
}

// WriteSourceCheck connects the certificate's program to the exact bytes
// used by image replay. All expression names here are compiler-generated.
func (e Endpoint) WriteSourceCheck(b *strings.Builder, witness, names, initial, source, expected string) {
	var holes []string
	if e.HasDelimitedControl() {
		holes = e.authored.holeTypes(nil)
	}
	fmt.Fprintf(b, "def %s : ByteArray := ", witness)
	WriteSourceBytes(b, e.Source)
	fmt.Fprintf(b, "\n#guard Koto.FiniteText.derive %s %s [%s] = some (⟨%s, %s, %s⟩, %s)\n",
		witness, e.hostOffset(), strings.Join(holes, ", "), names, initial, source, expected)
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
				fmt.Fprintf(&b, "%s %s ", LeanName(c.name), c.holeType())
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
