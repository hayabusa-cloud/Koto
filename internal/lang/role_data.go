// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"math/bits"
	"strings"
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

// Message types are local to a role. Keep each nominal name and its
// ordered definition so equal keys agree with MatchesMessage on payloads.
// The delimiters cannot occur in a source identifier.
func (t *roleType) messageKey() string {
	if t == roleBool {
		return t.name
	}
	if len(t.cases) != 0 {
		return t.name + "{" + strings.Join(t.cases, "|") + "}"
	}
	return t.record(func(f roleField, _ int) string {
		return f.name + ":" + f.kind.messageKey()
	})
}

// walkLeaves visits scalar fields in declaration order with their full path
// and original bit offset. Reduction may reorder the fields after this walk.
func (t *roleType) walkLeaves(path string, offset int, visit func(roleField, int)) {
	if len(t.fields) == 0 {
		visit(roleField{path, t}, offset)
		return
	}
	for _, f := range t.fields {
		f.kind.walkLeaves(path+"."+f.name, offset, visit)
		offset += f.kind.width
	}
}

var roleBool = &roleType{name: "Bool", width: 1, cases: []string{"false", "true"}}

func caseIndex(data []bool) int {
	index := 0
	for _, bit := range data {
		index <<= 1
		if bit {
			index++
		}
	}
	return index
}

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
		parts = append(parts, f.name+"="+kind.value(field))
	}
	return strings.Join(parts, ", ")
}

// describeWire names the fields covered by a slice of one message.
// A partial enum identifies a range of bits, never a particular case.
func (t *roleType) describeWire(start int, bits []bool) string {
	var fields []string
	t.walkLeaves(t.name, 0, func(f roleField, offset int) {
		lo, hi := max(start, offset), min(start+len(bits), offset+f.kind.width)
		if lo >= hi {
			return
		}
		part := bits[lo-start : hi-start]
		if len(part) == f.kind.width {
			fields = append(fields, f.name+"="+f.kind.value(part))
		} else {
			fields = append(fields, fmt.Sprintf("%s[%d:%d]=%v", f.name, lo-offset, hi-offset, part))
		}
	})
	return strings.Join(fields, ", ")
}

// The Boolean core uses slots in binding order. Function expansion is
// simultaneous substitution, so a helper cannot capture state or a resource.
type bitExpr struct {
	op            string
	index         int
	test, yes, no *bitExpr
	size          int
	origin        *reductionOrigin
}

func literal(v bool) *bitExpr {
	if v {
		return &bitExpr{op: "true", size: 1}
	}
	return &bitExpr{op: "false", size: 1}
}

func bitChoice(test, yes, no *bitExpr) *bitExpr {
	return &bitExpr{op: "ite", test: test, yes: yes, no: no, size: 1 + test.size + yes.size + no.size}
}

// Match the normalized expression that Lean sees. Separate calls can
// produce the same tree with different storage and reduction origins.
func (e *bitExpr) sameTree(other *bitExpr) bool {
	if e == other {
		return true
	}
	if e.size != other.size || e.op != other.op || e.index != other.index {
		return false
	}
	return e.op != "ite" || e.test.sameTree(other.test) && e.yes.sameTree(other.yes) && e.no.sameTree(other.no)
}

func (e *bitExpr) negated() *bitExpr {
	if e.op == "ite" && e.yes.op == "false" && e.no.op == "true" {
		return e.test
	}
	return nil
}

// Equality lowers to if x then y else !y.
func equalBits(x, y *bitExpr) *bitExpr {
	return bitChoice(x, y, bitChoice(y, literal(false), literal(true)))
}

// Keep the larger operand in the test, where it occurs only once.
// Revisit inner comparisons first so their actual sizes guide the choice.
func (e *bitExpr) balanceComparisons(joinBalanced bool) *bitExpr {
	if e.op != "ite" {
		return e
	}
	x := e.test.balanceComparisons(joinBalanced)
	y := e.yes.balanceComparisons(joinBalanced)
	var out *bitExpr
	if z := e.no.negated(); z != nil && e.yes.sameTree(z) {
		if x.size < y.size {
			x, y = y, x
		}
		out = equalBits(x, y)
	} else {
		no := e.no.balanceComparisons(joinBalanced)
		// In select(t, r, !r), the negation alone can force r to
		// balance. Compare both resulting operands before sharing.
		if joinBalanced && z != nil && x.size < y.size && y.sameTree(no.test) {
			out = equalBits(y, x)
		} else {
			out = bitChoice(x, y, no)
		}
	}
	out.origin = e.origin
	return out
}

type roleExpansion struct {
	error
	tree   *bitExpr
	expr   *roleExpr
	shrank bool
}

func (e *roleExpansion) canJoin() bool {
	// Every swap strictly shrinks its tree. Without one, comparing
	// the operands again would see exactly the same expressions.
	return e.shrank && e.tree.balanceComparisons(true).size <= MaxBranchNodes
}

func (p *roleChecker) bounded(e *bitExpr) *bitExpr {
	// Keep the original certificate and parameter use counts whenever
	// they fit. Substitution can change which operand is larger.
	if e.size <= MaxBranchNodes {
		return e
	}
	balanced := e.balanceComparisons(p.joinBalanced)
	if balanced.size <= MaxBranchNodes {
		return balanced
	}
	if p.err == nil {
		p.err = &roleExpansion{
			error:  fmt.Errorf("%s: expanded expression exceeds %d nodes", p.pos, MaxBranchNodes),
			tree:   e,
			shrank: balanced.size < e.size,
		}
	}
	return literal(false)
}

func (p *roleChecker) ite(test, yes, no *bitExpr) *bitExpr {
	return p.bounded(bitChoice(test, yes, no))
}

func (p *roleChecker) subst(e *bitExpr, args []*bitExpr, origins map[*reductionOrigin]*reductionOrigin) *bitExpr {
	switch e.op {
	case "slot":
		return args[e.index]
	case "ite":
		x, y := p.subst(e.test, args, origins), p.subst(e.yes, args, origins)
		var out *bitExpr
		// Reuse shared operands. Keep distinct origins until balancing.
		if e.no.negated() == e.yes {
			out = equalBits(x, y)
		} else {
			out = bitChoice(x, y, p.subst(e.no, args, origins))
		}
		out.origin = e.origin.atCall(args, origins)
		return p.bounded(out)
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

func (p *roleChecker) fresh(name string) {
	_, constant := p.constants[name]
	_, resource := p.names[name]
	_, function := p.functions[name]
	if constant || resource || function || p.types[name] != nil {
		p.fail("name %q is already declared", name)
	}
}

func (p *roleChecker) dataType(name string) *roleType {
	t := p.types[name]
	if t == nil {
		p.fail("unknown data type %q", name)
		return roleBool
	}
	return t
}

func (p *roleChecker) fields(raw []fieldSyntax) ([]roleField, int) {
	var fields []roleField
	var width int
	names := make(map[string]bool)
	for _, f := range raw {
		if names[f.name] {
			p.fail("duplicate field or parameter %q", f.name)
		}
		names[f.name] = true
		t := p.dataType(f.kind)
		width += t.width
		fields = append(fields, roleField{f.name, t})
	}
	return fields, width
}

func (p *roleChecker) declareType(d roleDecl) {
	t := &roleType{name: d.name, cases: d.cases}
	if len(d.cases) == 0 {
		t.fields, t.width = p.fields(d.params)
		if t.width < 1 || t.width > MaxBranchNodes {
			p.fail("record width must be between 1 and %d bits", MaxBranchNodes)
		}
	} else {
		for _, label := range d.cases {
			p.fresh(label)
			if label == d.name {
				p.fail("constructor shadows type %q", d.name)
			}
			p.constants[label] = roleValue{kind: t}
		}
		if n := len(t.cases); n&(n-1) != 0 {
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
	p.types[d.name] = t
}

func (p *roleChecker) bind(env roleEnv, name string, t *roleType, width int) {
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

func (p *roleChecker) scope(params []roleField) roleEnv {
	env := make(roleEnv)
	offset := 0
	for _, f := range params {
		p.bind(env, f.name, f.kind, offset)
		offset += f.kind.width
	}
	return env
}

func (p *roleChecker) declareFunction(d roleDecl) {
	params, _ := p.fields(d.params)
	t := p.dataType(d.kind)
	v := p.expr(p.scope(params), d.result)
	if v.kind != t {
		p.fail("%s returns %s, expected %s", d.name, v.kind.name, t.name)
	}
	p.functions[d.name] = roleFunction{params, v}
}

func (p *roleChecker) args(env roleEnv, raw []*roleExpr) []roleValue {
	var args []roleValue
	for _, e := range raw {
		args = append(args, p.expr(env, e))
	}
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

func (p *roleChecker) call(name string, args []roleValue) roleValue {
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
	origins := make(map[*reductionOrigin]*reductionOrigin)
	v := roleValue{kind: f.result.kind}
	for _, b := range f.result.bits {
		v.bits = append(v.bits, p.subst(b, slots, origins))
	}
	return v
}

func (p *roleChecker) asBool(v roleValue) *bitExpr {
	if v.kind != roleBool {
		p.fail("expected Bool, got %s", v.kind.name)
		return literal(false)
	}
	return v.bits[0]
}

func (p *roleChecker) expr(env roleEnv, e *roleExpr) roleValue {
	v := p.evalExpr(env, e)
	// Record the innermost call or operator that exceeded the limit.
	if limit, ok := p.err.(*roleExpansion); ok && limit.expr == nil {
		limit.expr = e
	}
	return v
}

func (p *roleChecker) evalExpr(env roleEnv, e *roleExpr) roleValue {
	bad := boolean(literal(false))
	if p.err != nil {
		return bad
	}
	p.pos = e.pos
	switch e.op {
	case "name":
		if v, ok := env[e.name]; ok {
			return v
		}
		if v, ok := p.constants[e.name]; ok {
			return v
		}
		p.fail("unbound value %q", e.name)
		return bad
	case "call":
		args := p.args(env, e.args)
		p.pos = e.pos
		return p.call(e.name, args)
	case "!":
		return boolean(p.ite(p.asBool(p.expr(env, e.args[0])), literal(false), literal(true)))
	case ".":
		v := p.expr(env, e.args[0])
		p.pos = e.pos
		offset := 0
		for _, f := range v.kind.fields {
			if e.name == f.name {
				return roleValue{f.kind, v.bits[offset : offset+f.kind.width]}
			}
			offset += f.kind.width
		}
		p.fail("%s has no field %q", v.kind.name, e.name)
		return bad
	}
	v := p.expr(env, e.args[0])
	w := p.expr(env, e.args[1])
	p.pos = e.pos
	if p.err != nil {
		return bad
	}
	switch e.op {
	case "&&":
		return boolean(p.ite(p.asBool(v), p.asBool(w), literal(false)))
	case "||":
		return boolean(p.ite(p.asBool(v), literal(true), p.asBool(w)))
	}
	if v.kind != w.kind {
		p.fail("cannot compare %s and %s", v.kind.name, w.kind.name)
		return bad
	}
	eq := literal(true)
	for i, x := range v.bits {
		same := p.bounded(equalBits(x, w.bits[i]))
		eq = p.ite(same, eq, literal(false))
	}
	if e.op == "!=" {
		eq = p.ite(eq, literal(false), literal(true))
	}
	return boolean(eq)
}
