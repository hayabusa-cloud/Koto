// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import "text/scanner"

// The formatter needs only the written protocol. In particular, parsing an
// application or a match does not require looking up its constructors.
type protocolSyntax struct {
	name  string
	types []portDecl
	body  []portStmt
}

type portDecl struct {
	pos scanner.Position
	Data
}

type portStmt struct {
	pos            scanner.Position
	op, name, kind string
	slot           Slot
	value          *portExpr
}

type portExpr struct {
	pos    scanner.Position
	name   string
	args   []*portExpr
	arms   []portArm
	rows   []choiceRow
	fields []string
}

type portArm struct {
	name, binder string
	value        *portExpr
}

type choiceRow struct {
	pos    scanner.Position
	tag    string
	offers []string
}

func (p *protocolParser) choiceTag() string {
	switch tag := p.text; tag {
	case "true", "false":
		p.next()
		return tag
	case "(":
		p.next()
		p.expect(")")
		return "()"
	default:
		return p.identifier()
	}
}

type protocolParser struct{ roleParser }

func parseProtocolSyntax(input *parser) (*protocolSyntax, error) {
	p := protocolParser{roleParser{input}}
	p.expect("protocol")
	s := &protocolSyntax{name: p.identifier()}
	p.expect("{")
	for p.err == nil && p.text == "type" {
		s.types = append(s.types, p.data())
	}
	for p.err == nil && p.text == "resource" {
		a := portStmt{pos: p.s.Position, op: p.text}
		p.next()
		a.slot = p.slot()
		p.expect(";")
		s.body = append(s.body, a)
	}
	for p.err == nil {
		a := portStmt{pos: p.s.Position, op: p.text}
		p.next()
		switch a.op {
		case "let":
			a.name = p.identifier()
			p.expect("=")
			a.value = p.expr(0)
		case "recv":
			a.kind = p.typeName()
			p.expect("as")
			a.name = p.identifier()
		case "send", "return":
			a.value = p.expr(0)
		case "acquire", "accept":
			a.slot = p.slot()
		case "release", "delegate":
			a.slot.Name = p.identifier()
		case "close":
		default:
			p.fail("unexpected protocol operation %q", a.op)
		}
		if (a.op == "recv" || a.op == "send") && p.text == "using" {
			p.next()
			a.slot.Name = p.identifier()
		}
		p.expect(";")
		s.body = append(s.body, a)
		if a.op == "return" {
			break
		}
	}
	p.expect("}")
	p.hostBlock()
	if p.tok != scanner.EOF {
		p.fail("unexpected input after protocol")
	}
	if p.err != nil {
		return nil, p.err
	}
	return s, nil
}

func (p *protocolParser) slot() Slot {
	kind := p.text
	if kind != "buffer" && kind != "fd" {
		p.fail("expected buffer or fd")
	}
	p.next()
	return Slot{kind, p.identifier()}
}

func (p *protocolParser) typeName() string {
	if p.text == "Unit" {
		p.next()
		return "Unit"
	}
	return p.roleParser.typeName()
}

func (p *protocolParser) data() portDecl {
	d := portDecl{pos: p.s.Position}
	p.next()
	d.Name = p.identifier()
	p.expect("=")
	d.Product = p.text == "("
	if d.Product {
		p.next()
	}
	for p.err == nil {
		m := Member{Name: p.identifier(), Type: "Unit"}
		if d.Product {
			p.expect(":")
			m.Type = p.typeName()
		} else if p.text == "(" {
			p.next()
			m.Type = p.typeName()
			p.expect(")")
		}
		d.Members = append(d.Members, m)
		if d.Product && p.text != "," || !d.Product && p.text != "|" {
			break
		}
		p.next()
	}
	if d.Product {
		p.expect(")")
	}
	p.expect(";")
	return d
}

func (p *protocolParser) expr(depth int) *portExpr {
	if depth > MaxBranchNodes {
		p.fail("protocol expression too deep")
	}
	if p.err != nil {
		return nil
	}
	e := &portExpr{pos: p.s.Position, name: p.text}
	switch e.name {
	case "(":
		p.next()
		p.expect(")")
		e.name = "()"
	case "true", "false":
		p.next()
	case "match":
		p.next()
		p.expect("(")
		e.args = []*portExpr{p.expr(depth + 1)}
		for p.err == nil {
			p.expect(",")
			arm := portArm{name: p.text}
			if p.text == "true" || p.text == "false" {
				p.next()
			} else {
				p.identifier()
			}
			if p.text == "(" {
				p.next()
				arm.binder = p.identifier()
				p.expect(")")
			}
			p.expect(":")
			arm.value = p.expr(depth + 1)
			e.arms = append(e.arms, arm)
			if p.text != "," {
				break
			}
		}
		p.expect(")")
	default:
		p.identifier()
		if e.name == "choose" && p.text == "[" {
			p.next()
			e.args = []*portExpr{p.expr(depth + 1)}
			for p.err == nil {
				p.expect(",")
				row := choiceRow{pos: p.s.Position}
				row.tag = p.choiceTag()
				p.expect(":")
				row.offers = append(row.offers, p.choiceTag())
				for p.err == nil && p.text == "|" {
					p.next()
					row.offers = append(row.offers, p.choiceTag())
				}
				e.rows = append(e.rows, row)
				if p.text != "," {
					break
				}
			}
			p.expect("]")
		} else if p.text == "(" {
			p.next()
			e.args = append(e.args, p.expr(depth+1))
			for p.err == nil && p.text == "," {
				p.next()
				e.args = append(e.args, p.expr(depth+1))
			}
			p.expect(")")
		}
	}
	for p.err == nil && p.text == "." {
		p.next()
		e.fields = append(e.fields, p.identifier())
	}
	return e
}
