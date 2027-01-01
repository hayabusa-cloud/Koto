// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"text/scanner"
)

// ownedType reserves a lexical name whose value can only be moved or released.
const ownedType Type = "resource"

// Boolean operators elaborate to one pure conditional. Only the
// frontend carries it. The control graph contains closed Unit and Bool values.
type boolChoice struct {
	test, yes, no Value
	size          int // nodes in the expanded surface expression
}

func (v Value) exprSize() int {
	if v.choice == nil {
		return 1
	}
	return v.choice.size
}

func choose(test, yes, no Value) Value {
	return Value{choice: &boolChoice{test, yes, no, 1 + test.exprSize() + yes.exprSize() + no.exprSize()}}
}

func negate(v Value) Value {
	return choose(v, Value{Type: Bool}, Value{Type: Bool, Bool: true})
}

func (p *parser) value() Value {
	v := p.conjunction()
	for p.text == "||" {
		p.next()
		v = choose(v, Value{Type: Bool, Bool: true}, p.conjunction())
	}
	return v
}

func (p *parser) conjunction() Value {
	v := p.comparison()
	for p.text == "&&" {
		p.next()
		v = choose(v, p.comparison(), Value{Type: Bool})
	}
	return v
}

func (p *parser) comparison() Value {
	v := p.unary()
	for p.text == "==" || p.text == "!=" {
		equal := p.text == "=="
		p.next()
		w := p.unary()
		// Both comparisons are symmetric on pure Booleans. Put the larger operand
		// in the condition, which occurs only once in the certificate.
		if v.exprSize() < w.exprSize() {
			v, w = w, v
		}
		if equal {
			v = choose(v, w, negate(w))
		} else {
			v = choose(v, negate(w), w)
		}
	}
	return v
}

func (p *parser) unary() Value {
	if p.text == "!" {
		p.next()
		return negate(p.unary())
	}
	return p.atom()
}

func (v Value) position(fallback scanner.Position) scanner.Position {
	if v.namePos != nil {
		return *v.namePos
	}
	return fallback
}

// Keep the failing operand when a Boolean expression is expanded or reordered.
type valueProblem struct {
	operand Value
	cause   error
}

func (p *valueProblem) at(pos scanner.Position) error {
	return fmt.Errorf("%s: %w", p.operand.position(pos), p.cause)
}

func (v Value) typeOf(env map[string]Type) (Type, *valueProblem) {
	if c := v.choice; c != nil {
		for _, operand := range [...]Value{c.test, c.yes, c.no} {
			ty, problem := operand.typeOf(env)
			if problem != nil {
				return "", problem
			}
			if ty != Bool {
				return "", &valueProblem{operand, fmt.Errorf("Boolean operator requires Bool, found %s", ty)}
			}
		}
		return Bool, nil
	}
	if v.Name == "" {
		return v.Type, nil
	}
	ty, ok := env[v.Name]
	if !ok {
		return "", &valueProblem{v, fmt.Errorf("unbound value %q", v.Name)}
	}
	if ty == ownedType {
		return "", &valueProblem{v, fmt.Errorf("owned resource %q requires a move or release", v.Name)}
	}
	return ty, nil
}

// eval runs after all-arm admission with an environment of closed values.
func (v Value) eval(env map[string]Value) Value {
	if c := v.choice; c != nil {
		if c.test.eval(env).Bool {
			return c.yes.eval(env)
		}
		return c.no.eval(env)
	}
	if v.Name != "" {
		return env[v.Name]
	}
	return v
}
