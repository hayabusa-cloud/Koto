// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"fmt"
	"maps"
	"reflect"
	"text/scanner"
)

// Role is a finite set of typed turns with potentially infinite execution.
// Code uses the ordinary endpoint ABI. Only entry addresses close a cycle.
type Role struct {
	Name, Source string
	Program      Program // host obligations of exactly the reachable actions
	Code         []Instruction
	Image        bool
	word         []roleMessage
	start        *roleCall
	states       []roleState
	entries      []roleEntry
}

type roleMessage struct {
	send bool
	kind *roleType
}

// Word keeps nominal messages intact during peer inference. Only the chosen
// route expands each message into its ordered bit transfers.
func (r *Role) Word() []SessionAction {
	word := make([]SessionAction, len(r.word))
	for i, m := range r.word {
		word[i] = SessionAction{Send: m.send, Type: Type(m.kind.name)}
	}
	return word
}

func (r *Role) MessageWidth(i int) int { return r.word[i].kind.width }

// WireField describes a leaf of a nominal message. The case index is the
// unsigned value at the given bit offset within the turn.
type WireField struct {
	Message int      `json:"message"`
	Send    bool     `json:"send"`
	Path    string   `json:"path"`
	Type    string   `json:"type"`
	Offset  int      `json:"offset"`
	Width   int      `json:"width"`
	Cases   []string `json:"cases"`
}

// WireFields exposes only the public session, never internal state fields.
func (r *Role) WireFields() []WireField {
	var out []WireField
	offset := 0
	for i, msg := range r.word {
		var visit func(string, *roleType)
		visit = func(path string, t *roleType) {
			if len(t.fields) == 0 {
				out = append(out, WireField{i, msg.send, path, t.name, offset, t.width, t.cases})
				offset += t.width
				return
			}
			for _, f := range t.fields {
				visit(path+"."+f.name, f.kind)
			}
		}
		visit(msg.kind.name, msg.kind)
	}
	return out
}

func (r *Role) MatchesMessage(i int, other *Role, j int) bool {
	a, b := r.word[i], other.word[j]
	return a.send != b.send && reflect.DeepEqual(a.kind, b.kind)
}

type roleCall struct {
	pos   scanner.Position
	name  string
	args  []roleValue
	label int
}

type roleState struct {
	name      string
	params    []roleField
	width     int
	invariant *bitExpr
	body      *roleBody
}

// Each send, recv or bind is one bit in the normalized source.
type roleBody struct {
	op       string
	bit      *bitExpr
	next, no *roleBody
	call     *roleCall
}

type roleParser struct {
	*parser
	role      *Role
	types     map[string]*roleType
	constants roleEnv
	functions map[string]roleFunction
	calls     []*roleCall
}

func parseRole(path string, data []byte) (*Role, error) {
	r := &Role{Source: string(data)}
	p := roleParser{
		parser: newParser(path, bytes.NewReader(data)), role: r,
		types:     map[string]*roleType{"Bool": roleBool},
		constants: roleEnv{"false": boolean(literal(false)), "true": boolean(literal(true))},
		functions: make(map[string]roleFunction),
	}
	p.expect("role")
	r.Name = p.identifier()
	p.expect("{")
	for p.err == nil && (p.text == "type" || p.text == "fn" || p.text == "resource") {
		switch p.text {
		case "type":
			p.declareType()
		case "fn":
			p.declareFunction()
		case "resource":
			p.next()
			kind := p.text
			if kind != "buffer" && kind != "fd" {
				p.fail("expected buffer or fd")
			}
			p.next()
			name := p.identifier()
			p.fresh(name)
			p.expect(";")
			id := len(r.Program.Resources)
			p.names[name] = id
			r.Program.Resources = append(r.Program.Resources, Resource{kind, name, id})
		}
	}
	p.expect("session")
	for p.err == nil && (p.text == "!" || p.text == "?") {
		send := p.text == "!"
		p.next()
		r.word = append(r.word, roleMessage{send, p.dataType()})
		p.expect(".")
	}
	if len(r.word) == 0 {
		p.fail("recurrence needs a nonempty session word")
	}
	p.expect("repeat")
	p.expect(";")
	p.expect("start")
	r.start = p.destination(nil)
	labels := make(map[string]int)
	for p.err == nil && p.text == "state" {
		p.next()
		name := p.identifier()
		if _, exists := labels[name]; exists {
			p.fail("duplicate state %q", name)
		}
		labels[name] = len(r.states)
		params, width := p.fields()
		env := p.scope(params)
		p.expect("{")
		inv := literal(true)
		if p.text == "invariant" {
			p.next()
			inv = p.asBool(p.expr(env, 0))
			p.expect(";")
		}
		body := p.turn(env, width, 0)
		p.expect("}")
		r.states = append(r.states, roleState{name, params, width, inv, body})
	}
	p.expect("}")
	if p.tok != scanner.EOF {
		p.fail("unexpected input after role")
	}
	if p.err != nil {
		return nil, p.err
	}
	for _, call := range p.calls {
		label, ok := labels[call.name]
		if !ok {
			return nil, fmt.Errorf("%s: unknown state %q", call.pos, call.name)
		}
		if err := checkArgs(call.name, r.states[label].params, call.args); err != nil {
			return nil, fmt.Errorf("%s: %w", call.pos, err)
		}
		call.label = label
	}
	r.Program.Result = Value{Type: Unit}
	r.Program.HasSession = true
	return r, nil
}

func (p *roleParser) destination(env roleEnv) *roleCall {
	c := &roleCall{pos: p.s.Position, name: p.identifier(), args: p.args(env)}
	p.expect(";")
	p.calls = append(p.calls, c)
	return c
}

func (p *roleParser) turn(env roleEnv, width, phase int) *roleBody {
	var first *roleBody
	tail := &first
	push := func(node *roleBody) { *tail = node; tail = &node.next }
	for p.err == nil {
		op := p.text
		p.next()
		switch op {
		case "let":
			name := p.identifier()
			p.expect("=")
			v := p.expr(env, 0)
			p.bind(env, name, v.kind, width)
			width += v.kind.width
			for _, b := range v.bits {
				push(&roleBody{op: "bind", bit: b})
			}
			p.expect(";")
		case "recv", "send":
			if phase == len(p.role.word) {
				p.fail("session word complete, expected become or close")
				return nil
			}
			msg := p.role.word[phase]
			if msg.send != (op == "send") {
				p.fail("wrong direction at session action %d", phase+1)
				return nil
			}
			phase++
			var t *roleType
			if op == "recv" {
				t = p.dataType()
				p.expect("as")
				p.bind(env, p.identifier(), t, width)
				width += t.width
				for range t.width {
					push(&roleBody{op: "recv"})
				}
			} else {
				v := p.expr(env, 0)
				t = v.kind
				for _, b := range v.bits {
					push(&roleBody{op: "send", bit: b})
				}
			}
			if t != msg.kind {
				p.fail("%s requires %s, found %s", op, msg.kind.name, t.name)
			}
			p.expect(";")
		case "if":
			t := p.asBool(p.expr(env, 0))
			p.expect("{")
			y := p.turn(maps.Clone(env), width, phase)
			p.expect("}")
			p.expect("else")
			p.expect("{")
			n := p.turn(env, width, phase)
			p.expect("}")
			push(&roleBody{op: "branch", bit: t, next: y, no: n})
			return first
		case "become", "close":
			if phase != len(p.role.word) {
				p.fail("%s leaves %d session actions outstanding", op, len(p.role.word)-phase)
				return nil
			}
			if op == "become" {
				push(&roleBody{op: "become", call: p.destination(env)})
			} else {
				p.expect(";")
				for _, r := range p.role.Program.Resources {
					p.expect("release")
					p.expect(r.Name)
					p.expect(";")
				}
				p.expect("return")
				p.expect("(")
				p.expect(")")
				p.expect(";")
				push(&roleBody{op: "finish"})
			}
			return first
		default:
			p.fail("expected let, recv, send, if, become or close, found %q", op)
		}
	}
	return nil
}
