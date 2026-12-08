// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"io"
	"strings"
	"text/scanner"
)

type constructor struct {
	term    string
	scheme  string
	display string
}

// InferConstructor returns a principal scheme and a certificate covering all its ground instances.
func InferConstructor(input io.Reader) (string, string, error) {
	p := newParser("expression", input)
	var variables []string
	fresh := func() constructor {
		name := fmt.Sprintf("a%d", len(variables))
		variables = append(variables, name)
		return constructor{scheme: ".fresh", display: name}
	}
	combine := func(term, scheme, op string, a, b constructor) constructor {
		return constructor{term, "(." + scheme + " " + a.scheme + " " + b.scheme + ")", "(" + a.display + " " + op + " " + b.display + ")"}
	}
	var read func() constructor
	read = func() constructor {
		token := p.text
		p.next()
		switch token {
		case "true", "false":
			return constructor{"(.lit " + token + ")", ".bool", "Bool"}
		case "(":
			if p.text == ")" {
				p.next()
				return constructor{".unit", ".unit", "Unit"}
			}
			a := read()
			if p.text == ")" {
				p.next()
				return a
			}
			p.expect(",")
			if p.err != nil {
				return constructor{}
			}
			b := read()
			p.expect(")")
			return combine("(.pair "+a.term+" "+b.term+")", "prod", "×", a, b)
		case "inl", "inr":
			a := read()
			v := fresh()
			term := "(." + token + " " + a.term + ")"
			if token == "inl" {
				return combine(term, "sum", "+", a, v)
			}
			return combine(term, "sum", "+", v, a)
		default:
			p.fail("expected (), a Boolean, a pair, inl, or inr")
			return constructor{}
		}
	}
	expr := read()
	if p.err != nil {
		return "", "", p.err
	}
	if p.tok != scanner.EOF {
		p.fail("unexpected token %q after expression", p.text)
		return "", "", p.err
	}
	display := expr.display
	if len(variables) > 0 {
		display = "∀ " + strings.Join(variables, " ") + ". " + display
	}
	cert := fmt.Sprintf("import Proof\nopen Koto.Principal\nnamespace Koto.ConstructorCertificate\ndef term : Expr := %s\ndef scheme : Scheme := %s\ntheorem inferred : infer term = scheme := rfl\ntheorem exact_instances (t : Ty) : scheme.fits t = true ↔ Typed term t := inferred ▸ principal term t\n#print axioms exact_instances\nend Koto.ConstructorCertificate\n", expr.term, expr.scheme)
	return display, cert, nil
}
