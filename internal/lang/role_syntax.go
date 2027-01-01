// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import "text/scanner"

// The formatter stops at the written role. Names, wire types, session
// progress and ownership are checked only when elaborating it into a Role.
type roleSyntax struct {
	name   string
	decls  []roleDecl
	serve  *serviceSyntax
	word   []messageSyntax
	start  *roleExpr
	states []stateSyntax
}

type serviceSyntax struct {
	pos     scanner.Position
	initial *roleExpr
	step    string
	laws    []roleDecl
}

type roleDecl struct {
	pos            scanner.Position
	op, name, kind string
	cases          []string
	params         []fieldSyntax
	result         *roleExpr
}

type fieldSyntax struct {
	name, kind string
}

type messageSyntax struct {
	pos  scanner.Position
	send bool
	kind string
}

type stateSyntax struct {
	pos       scanner.Position
	name      string
	params    []fieldSyntax
	invariant *roleExpr
	body      []turnStmt
}

type turnStmt struct {
	pos            scanner.Position
	op, name, kind string
	value          *roleExpr
	yes, no        []turnStmt
	releases       []releaseSyntax
}

type releaseSyntax struct {
	pos  scanner.Position
	name string
}

type roleExpr struct {
	pos      scanner.Position
	op, name string
	args     []*roleExpr
}

type roleParser struct{ *parser }

func parseRoleSyntax(input *parser) (*roleSyntax, error) {
	p := roleParser{input}
	p.expect("role")
	r := &roleSyntax{name: p.identifier()}
	p.expect("{")
	for p.err == nil && (p.text == "type" || p.text == "fn" || p.text == "resource" || p.text == "reduce") {
		r.decls = append(r.decls, p.declaration())
	}
	if p.text == "serve" {
		r.serve = p.service()
	} else {
		p.states(r)
	}
	p.expect("}")
	p.hostBlock()
	if p.tok != scanner.EOF {
		p.fail("unexpected input after role")
	}
	if p.err != nil {
		return nil, p.err
	}
	return r, nil
}

func (p *roleParser) service() *serviceSyntax {
	s := &serviceSyntax{pos: p.s.Position}
	p.next()
	p.expect("(")
	s.initial = p.expr(0)
	p.expect(",")
	s.step = p.identifier()
	p.expect(")")
	if p.text == ";" {
		p.next()
		return s
	}
	p.expect("{")
	for p.err == nil && p.text == "law" {
		d := roleDecl{pos: p.s.Position, op: "law"}
		p.next()
		d.name = p.identifier()
		p.expect("(")
		for i := range 3 {
			if i != 0 {
				p.expect(",")
			}
			d.params = append(d.params, fieldSyntax{name: p.identifier()})
		}
		p.expect(")")
		p.expect("=")
		d.result = p.expr(0)
		p.expect(";")
		s.laws = append(s.laws, d)
	}
	if len(s.laws) == 0 {
		p.fail("expected a service law")
	}
	p.expect("}")
	return s
}

func (p *roleParser) states(r *roleSyntax) {
	p.expect("session")
	for p.err == nil && (p.text == "!" || p.text == "?") {
		m := messageSyntax{pos: p.s.Position, send: p.text == "!"}
		p.next()
		m.kind = p.typeName()
		r.word = append(r.word, m)
		p.expect(".")
	}
	if len(r.word) == 0 {
		p.fail("recurrence needs a nonempty session word")
	}
	p.expect("repeat")
	p.expect(";")
	p.expect("start")
	r.start = p.destination()
	for p.err == nil && p.text == "state" {
		p.next()
		s := stateSyntax{pos: p.s.Position, name: p.identifier()}
		s.params = p.fields()
		p.expect("{")
		if p.text == "invariant" {
			p.next()
			s.invariant = p.expr(0)
			p.expect(";")
		}
		s.body = p.turn()
		p.expect("}")
		r.states = append(r.states, s)
	}
	if len(r.states) == 0 {
		p.fail("expected a state declaration")
	}
}

func (p *roleParser) identifier() string {
	name := p.text
	if p.tok != scanner.Ident || reserved(name) || name == "_" {
		p.fail("expected an identifier, found %q", name)
	}
	switch name {
	case "role", "type", "fn", "state", "start", "become", "invariant", "repeat", "select":
		p.fail("reserved role name %q", name)
	}
	p.next()
	return name
}

func (p *roleParser) typeName() string {
	if p.text == "Bool" {
		p.next()
		return "Bool"
	}
	return p.identifier()
}

func (p *roleParser) fields() []fieldSyntax {
	var fields []fieldSyntax
	p.expect("(")
	for p.text != ")" && p.err == nil {
		name := p.identifier()
		p.expect(":")
		fields = append(fields, fieldSyntax{name, p.typeName()})
		if p.text != "," {
			break
		}
		p.next()
	}
	p.expect(")")
	return fields
}

func (p *roleParser) declaration() roleDecl {
	d := roleDecl{pos: p.s.Position, op: p.text}
	p.next()
	switch d.op {
	case "reduce":
		if p.text == "fn" {
			fn := p.declaration()
			fn.op = "reduceFn"
			return fn
		}
		d.result = p.expr(0)
	case "resource":
		d.kind = p.text
		if d.kind != "buffer" && d.kind != "fd" {
			p.fail("expected buffer or fd")
		}
		p.next()
		d.name = p.identifier()
	case "fn":
		d.name = p.identifier()
		d.params = p.fields()
		p.expect(":")
		d.kind = p.typeName()
		p.expect("=")
		d.result = p.expr(0)
	case "type":
		d.name = p.identifier()
		p.expect("=")
		if p.text == "(" {
			d.params = p.fields()
		} else {
			d.cases = append(d.cases, p.identifier())
			if p.text != "|" {
				p.fail("expected at least two enum cases separated by |")
			}
			for p.err == nil && p.text == "|" {
				p.next()
				d.cases = append(d.cases, p.identifier())
			}
		}
	}
	p.expect(";")
	return d
}

func (p *roleParser) destination() *roleExpr {
	c := &roleExpr{pos: p.s.Position, op: "call", name: p.identifier()}
	c.args = p.args()
	p.expect(";")
	return c
}

func (p *roleParser) turn() []turnStmt {
	var body []turnStmt
	for p.err == nil {
		s := turnStmt{pos: p.s.Position, op: p.text}
		p.next()
		switch s.op {
		case "let":
			s.name = p.identifier()
			p.expect("=")
			s.value = p.expr(0)
			p.expect(";")
		case "recv":
			s.kind = p.typeName()
			p.expect("as")
			s.name = p.identifier()
			p.expect(";")
		case "send":
			s.value = p.expr(0)
			p.expect(";")
		case "if":
			s.value = p.expr(0)
			p.expect("{")
			s.yes = p.turn()
			p.expect("}")
			p.expect("else")
			p.expect("{")
			s.no = p.turn()
			p.expect("}")
			return append(body, s)
		case "become":
			s.value = p.destination()
			return append(body, s)
		case "close":
			p.expect(";")
			for p.err == nil && p.text == "release" {
				pos := p.s.Position
				p.next()
				s.releases = append(s.releases, releaseSyntax{pos, p.identifier()})
				p.expect(";")
			}
			p.expect("return")
			p.expect("(")
			p.expect(")")
			p.expect(";")
			return append(body, s)
		default:
			p.fail("expected let, recv, send, if, become or close, found %q", s.op)
		}
		body = append(body, s)
	}
	return nil
}

func (p *roleParser) args() []*roleExpr {
	var args []*roleExpr
	p.expect("(")
	for p.err == nil && p.text != ")" {
		args = append(args, p.expr(0))
		if p.text != "," {
			break
		}
		p.next()
	}
	p.expect(")")
	return args
}

func (p *roleParser) atomValue() *roleExpr {
	e := &roleExpr{pos: p.s.Position}
	switch p.text {
	case "!":
		p.next()
		e.op = "!"
		e.args = []*roleExpr{p.atomValue()}
		return e
	case "(":
		p.next()
		e = p.expr(0)
		p.expect(")")
	default:
		e.op = "name"
		switch p.text {
		case "true", "false", "select":
			e.name = p.text
			p.next()
		default:
			e.name = p.identifier()
		}
		if p.text == "(" || e.name == "select" {
			e.op = "call"
			e.args = p.args()
		}
	}
	for p.err == nil && p.text == "." {
		p.next()
		e = &roleExpr{pos: p.s.Position, op: ".", name: p.identifier(), args: []*roleExpr{e}}
	}
	return e
}

func (p *roleParser) expr(min int) *roleExpr {
	v := p.atomValue()
	for p.err == nil {
		prec := 0
		switch p.text {
		case "||":
			prec = 1
		case "&&":
			prec = 2
		case "==", "!=":
			prec = 3
		}
		if prec <= min {
			break
		}
		pos, op := p.s.Position, p.text
		p.next()
		v = &roleExpr{pos: pos, op: op, args: []*roleExpr{v, p.expr(prec)}}
	}
	return v
}
