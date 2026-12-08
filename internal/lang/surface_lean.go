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
	b.WriteString("(String.ofList [")
	for i, c := range name {
		if i != 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.QuoteRune(c))
	}
	b.WriteString("])")
	return b.String()
}

func leanExpr(value Value) string {
	if c := value.choice; c != nil {
		return fmt.Sprintf("(.choose %s %s %s)", leanExpr(c.test), leanExpr(c.yes), leanExpr(c.no))
	}
	if value.Name != "" {
		return fmt.Sprintf("(.var %s)", LeanName(value.Name))
	}
	return "(.literal " + LeanValue(value) + ")"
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
				fmt.Fprintf(&b, "(.define %s %s ", LeanName(action.Bind), leanExpr(action.Value))
			case action.Kind == "send":
				fmt.Fprintf(&b, "(.send %s ", leanExpr(action.Value))
			case action.Kind == "recv" && action.Bind != "":
				fmt.Fprintf(&b, "(.receive .%s %s ", strings.ToLower(string(action.Payload)), LeanName(action.Bind))
			default:
				fmt.Fprintf(&b, "(.action %s ", p.LeanAction(action))
			}
		}
		if choice := source.Choice; choice != nil {
			fmt.Fprintf(&b, "(.branch %s ", leanExpr(choice.Condition))
			body(choice.Yes)
			b.WriteByte(' ')
			body(choice.No)
			b.WriteByte(')')
		} else {
			fmt.Fprintf(&b, "(.pure %s)", leanExpr(source.Result))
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
	return fmt.Sprintf("((Koto.%s.elaborate %s %s).get (by decide))", elaborator, p.leanInputs(), p.leanLexicalTerm())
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
				fmt.Fprintf(&b, "(.send %s)", leanExpr(a.Value))
			case "let":
				fmt.Fprintf(&b, "(.define %s %s)", LeanName(a.Bind), leanExpr(a.Value))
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
		if j := source.join; j != nil {
			fmt.Fprintf(&b, "(.join %s [", leanExpr(j.condition))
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
					b.WriteString(leanExpr(v))
				}
				b.WriteByte(']')
			}
			b.WriteByte(' ')
			body(j.body)
			b.WriteByte(')')
		} else if choice := source.Choice; choice != nil {
			fmt.Fprintf(&b, "(.branch %s ", leanExpr(choice.Condition))
			body(choice.Yes)
			b.WriteByte(' ')
			body(choice.No)
			b.WriteByte(')')
		} else {
			fmt.Fprintf(&b, "(.ret %s)", leanExpr(source.Result))
		}
		b.WriteString(strings.Repeat(")", len(source.Actions)))
	}
	body(p)
	return b.String()
}
