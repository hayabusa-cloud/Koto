// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"math/bits"
	"strings"
	"text/scanner"
)

// A role type has nominal identity. Products concatenate their fields in
// declaration order. Every bit pattern must have a source value.
type roleType struct {
	name   string
	width  int
	fields []roleField
	cases  []string
}

type roleField struct {
	name string
	kind *roleType
}

var roleBool = &roleType{name: "Bool", width: 1, cases: []string{"false", "true"}}

// Describe a failed invariant in the vocabulary of the state declaration.
func describeFields(fields []roleField, data []bool) string {
	var parts []string
	for _, f := range fields {
		kind := f.kind
		field := data[:kind.width]
		data = data[kind.width:]
		if len(kind.fields) != 0 {
			parts = append(parts, f.name+"="+kind.name+"("+describeFields(kind.fields, field)+")")
			continue
		}
		index := 0
		for _, b := range field {
			index <<= 1
			if b {
				index++
			}
		}
		parts = append(parts, f.name+"="+kind.cases[index])
	}
	return strings.Join(parts, ", ")
}

// The Boolean core uses slots in binding order. Function expansion is
// simultaneous substitution, so a helper cannot capture state or a resource.
type bitExpr struct {
	op            string
	index         int
	test, yes, no *bitExpr
	size          int
}

func literal(v bool) *bitExpr {
	if v {
		return &bitExpr{op: "true", size: 1}
	}
	return &bitExpr{op: "false", size: 1}
}

func (p *roleParser) ite(test, yes, no *bitExpr) *bitExpr {
	size := 1 + test.size + yes.size + no.size
	if size > MaxBranchNodes {
		p.fail("expanded expression exceeds %d nodes", MaxBranchNodes)
		return literal(false)
	}
	return &bitExpr{op: "ite", test: test, yes: yes, no: no, size: size}
}

func (p *roleParser) subst(e *bitExpr, args []*bitExpr) *bitExpr {
	switch e.op {
	case "slot":
		return args[e.index]
	case "ite":
		return p.ite(p.subst(e.test, args), p.subst(e.yes, args), p.subst(e.no, args))
	default:
		return e
	}
}

func (e *bitExpr) eval(env []bool) bool {
	switch e.op {
	case "slot":
		return env[e.index]
	case "ite":
		if e.test.eval(env) {
			return e.yes.eval(env)
		}
		return e.no.eval(env)
	default:
		return e.op == "true"
	}
}

type roleValue struct {
	kind *roleType
	bits []*bitExpr
}

func boolean(e *bitExpr) roleValue { return roleValue{roleBool, []*bitExpr{e}} }

type roleEnv map[string]roleValue

type roleFunction struct {
	params []roleField
	result roleValue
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

func (p *roleParser) fresh(name string) {
	_, constant := p.constants[name]
	_, resource := p.names[name]
	_, function := p.functions[name]
	if constant || resource || function || p.types[name] != nil {
		p.fail("name %q is already declared", name)
	}
}

func (p *roleParser) dataType() *roleType {
	t := p.types[p.text]
	if t == nil {
		p.fail("unknown data type %q", p.text)
		return roleBool
	}
	p.next()
	return t
}

func (p *roleParser) fields() ([]roleField, int) {
	var fields []roleField
	var width int
	names := make(map[string]bool)
	p.expect("(")
	for p.text != ")" && p.err == nil {
		name := p.identifier()
		if names[name] {
			p.fail("duplicate field or parameter %q", name)
		}
		names[name] = true
		p.expect(":")
		t := p.dataType()
		width += t.width
		fields = append(fields, roleField{name, t})
		if p.text != "," {
			break
		}
		p.next()
	}
	p.expect(")")
	return fields, width
}

func (p *roleParser) declareType() {
	p.expect("type")
	name := p.identifier()
	p.fresh(name)
	p.expect("=")
	t := &roleType{name: name}
	if p.text == "(" {
		t.fields, t.width = p.fields()
		if t.width < 1 || t.width > MaxBranchNodes {
			p.fail("record width must be between 1 and %d bits", MaxBranchNodes)
		}
	} else {
		for p.err == nil {
			label := p.identifier()
			p.fresh(label)
			if label == name {
				p.fail("constructor shadows type %q", name)
			}
			t.cases = append(t.cases, label)
			p.constants[label] = roleValue{kind: t}
			if p.text != "|" {
				break
			}
			p.next()
		}
		if n := len(t.cases); n < 2 || n&(n-1) != 0 {
			p.fail("enum needs a power of two cases (at least two) for a total wire encoding")
			return
		}
		t.width = bits.Len(uint(len(t.cases) - 1))
		for i, label := range t.cases {
			v := roleValue{kind: t}
			for j := t.width - 1; j >= 0; j-- {
				v.bits = append(v.bits, literal(i&(1<<j) != 0))
			}
			p.constants[label] = v
		}
	}
	p.expect(";")
	p.types[name] = t
}

func (p *roleParser) bind(env roleEnv, name string, t *roleType, width int) {
	p.fresh(name)
	if _, exists := env[name]; exists {
		p.fail("duplicate binding %q", name)
	}
	v := roleValue{kind: t}
	for i := range t.width {
		v.bits = append(v.bits, &bitExpr{op: "slot", index: width + i, size: 1})
	}
	env[name] = v
}

func (p *roleParser) scope(params []roleField) roleEnv {
	env := make(roleEnv)
	offset := 0
	for _, f := range params {
		p.bind(env, f.name, f.kind, offset)
		offset += f.kind.width
	}
	return env
}

func (p *roleParser) declareFunction() {
	p.expect("fn")
	name := p.identifier()
	p.fresh(name)
	params, _ := p.fields()
	p.expect(":")
	t := p.dataType()
	p.expect("=")
	v := p.expr(p.scope(params), 0)
	if v.kind != t {
		p.fail("%s returns %s, expected %s", name, v.kind.name, t.name)
	}
	p.expect(";")
	p.functions[name] = roleFunction{params, v}
}

func (p *roleParser) args(env roleEnv) []roleValue {
	var args []roleValue
	p.expect("(")
	for p.err == nil && p.text != ")" {
		args = append(args, p.expr(env, 0))
		if p.text != "," {
			break
		}
		p.next()
	}
	p.expect(")")
	return args
}

func checkArgs(name string, params []roleField, args []roleValue) error {
	if len(params) != len(args) {
		return fmt.Errorf("%s needs %d arguments, got %d", name, len(params), len(args))
	}
	for i, f := range params {
		if args[i].kind != f.kind {
			return fmt.Errorf("%s argument %s needs %s, got %s", name, f.name, f.kind.name, args[i].kind.name)
		}
	}
	return nil
}

func flatten(args []roleValue) []*bitExpr {
	var out []*bitExpr
	for _, v := range args {
		out = append(out, v.bits...)
	}
	return out
}

func (p *roleParser) call(name string, args []roleValue) roleValue {
	bad := boolean(literal(false))
	if p.err != nil {
		return bad
	}
	if name == "select" {
		if len(args) != 3 || args[0].kind != roleBool || args[1].kind != args[2].kind {
			p.fail("select needs a Bool and two values of the same type")
			return bad
		}
		v := roleValue{kind: args[1].kind}
		for i, b := range args[1].bits {
			v.bits = append(v.bits, p.ite(args[0].bits[0], b, args[2].bits[i]))
		}
		return v
	}
	if t := p.types[name]; t != nil && len(t.fields) > 0 {
		if err := checkArgs(name, t.fields, args); err != nil {
			p.fail("%v", err)
			return bad
		}
		return roleValue{t, flatten(args)}
	}
	f, ok := p.functions[name]
	if !ok {
		p.fail("unknown constructor or pure function %q", name)
		return bad
	}
	if err := checkArgs(name, f.params, args); err != nil {
		p.fail("%v", err)
		return bad
	}
	slots := flatten(args)
	v := roleValue{kind: f.result.kind}
	for _, b := range f.result.bits {
		v.bits = append(v.bits, p.subst(b, slots))
	}
	return v
}

func (p *roleParser) atomValue(env roleEnv) roleValue {
	bad := boolean(literal(false))
	if p.err != nil {
		return bad
	}
	var v roleValue
	switch p.text {
	case "!":
		p.next()
		return boolean(p.ite(p.asBool(p.atomValue(env)), literal(false), literal(true)))
	case "(":
		p.next()
		v = p.expr(env, 0)
		p.expect(")")
	default:
		name := p.text
		p.next()
		if p.text == "(" {
			v = p.call(name, p.args(env))
		} else if val, ok := env[name]; ok {
			v = val
		} else if val, ok := p.constants[name]; ok {
			v = val
		} else {
			p.fail("unbound value %q", name)
			return bad
		}
	}
	for p.text == "." && p.err == nil {
		p.next()
		field := p.identifier()
		offset := 0
		var selected roleValue
		for _, f := range v.kind.fields {
			if field == f.name {
				selected = roleValue{f.kind, v.bits[offset : offset+f.kind.width]}
				break
			}
			offset += f.kind.width
		}
		if selected.kind == nil {
			p.fail("%s has no field %q", v.kind.name, field)
			return bad
		}
		v = selected
	}
	return v
}

func (p *roleParser) asBool(v roleValue) *bitExpr {
	if v.kind != roleBool {
		p.fail("expected Bool, got %s", v.kind.name)
		return literal(false)
	}
	return v.bits[0]
}

func (p *roleParser) expr(env roleEnv, min int) roleValue {
	v := p.atomValue(env)
	for p.err == nil {
		op := p.text
		prec := 0
		switch op {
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
		p.next()
		w := p.expr(env, prec)
		if p.err != nil {
			return boolean(literal(false))
		}
		switch op {
		case "&&":
			v = boolean(p.ite(p.asBool(v), p.asBool(w), literal(false)))
		case "||":
			v = boolean(p.ite(p.asBool(v), literal(true), p.asBool(w)))
		default:
			if v.kind != w.kind {
				p.fail("cannot compare %s and %s", v.kind.name, w.kind.name)
				return boolean(literal(false))
			}
			eq := literal(true)
			for i, x := range v.bits {
				y := w.bits[i]
				same := p.ite(x, y, p.ite(y, literal(false), literal(true)))
				eq = p.ite(same, eq, literal(false))
			}
			if op == "!=" {
				eq = p.ite(eq, literal(false), literal(true))
			}
			v = boolean(eq)
		}
	}
	return v
}
