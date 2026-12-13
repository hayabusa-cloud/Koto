// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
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

type roleChecker struct {
	pos       scanner.Position
	err       error
	role      *Role
	names     map[string]int
	types     map[string]*roleType
	constants roleEnv
	functions map[string]roleFunction
	calls     []*roleCall
}

func (p *roleChecker) fail(format string, args ...any) {
	if p.err == nil {
		p.err = fmt.Errorf("%s: %s", p.pos, fmt.Sprintf(format, args...))
	}
}

func (s *roleSyntax) elaborate(source []byte) (*Role, error) {
	r := &Role{Name: s.name, Source: string(source)}
	p := roleChecker{
		role:      r,
		names:     make(map[string]int),
		types:     map[string]*roleType{"Bool": roleBool},
		constants: roleEnv{"false": boolean(literal(false)), "true": boolean(literal(true))},
		functions: make(map[string]roleFunction),
	}
	for _, d := range s.decls {
		p.pos = d.pos
		p.fresh(d.name)
		switch d.op {
		case "type":
			p.declareType(d)
		case "fn":
			p.declareFunction(d)
		case "resource":
			id := len(r.Program.Resources)
			p.names[d.name] = id
			r.Program.Resources = append(r.Program.Resources, Resource{d.kind, d.name, id})
		}
		if p.err != nil {
			return nil, p.err
		}
	}
	for _, m := range s.word {
		p.pos = m.pos
		r.word = append(r.word, roleMessage{m.send, p.dataType(m.kind)})
	}
	r.start = p.destination(nil, s.start)
	labels := make(map[string]int)
	for _, state := range s.states {
		p.pos = state.pos
		if _, exists := labels[state.name]; exists {
			p.fail("duplicate state %q", state.name)
		}
		labels[state.name] = len(r.states)
		params, width := p.fields(state.params)
		env := p.scope(params)
		inv := literal(true)
		if state.invariant != nil {
			inv = p.asBool(p.expr(env, state.invariant))
		}
		body := p.turn(state.body, env, width, 0)
		r.states = append(r.states, roleState{state.name, params, width, inv, body})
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

func (p *roleChecker) destination(env roleEnv, e *roleExpr) *roleCall {
	c := &roleCall{pos: e.pos, name: e.name, args: p.args(env, e.args)}
	p.calls = append(p.calls, c)
	return c
}

func (p *roleChecker) turn(body []turnStmt, env roleEnv, width, phase int) *roleBody {
	var first *roleBody
	tail := &first
	push := func(node *roleBody) { *tail = node; tail = &node.next }
	for _, s := range body {
		if p.err != nil {
			return nil
		}
		p.pos = s.pos
		switch s.op {
		case "let":
			v := p.expr(env, s.value)
			p.bind(env, s.name, v.kind, width)
			width += v.kind.width
			for _, b := range v.bits {
				push(&roleBody{op: "bind", bit: b})
			}
		case "recv", "send":
			if phase == len(p.role.word) {
				p.fail("session word complete, expected become or close")
				return nil
			}
			msg := p.role.word[phase]
			if msg.send != (s.op == "send") {
				p.fail("wrong direction at session action %d", phase+1)
				return nil
			}
			phase++
			var t *roleType
			if s.op == "recv" {
				t = p.dataType(s.kind)
				p.bind(env, s.name, t, width)
				width += t.width
				for range t.width {
					push(&roleBody{op: "recv"})
				}
			} else {
				v := p.expr(env, s.value)
				t = v.kind
				for _, b := range v.bits {
					push(&roleBody{op: "send", bit: b})
				}
			}
			if t != msg.kind {
				p.fail("%s requires %s, found %s", s.op, msg.kind.name, t.name)
			}
		case "if":
			t := p.asBool(p.expr(env, s.value))
			y := p.turn(s.yes, maps.Clone(env), width, phase)
			n := p.turn(s.no, env, width, phase)
			push(&roleBody{op: "branch", bit: t, next: y, no: n})
		case "become", "close":
			if phase != len(p.role.word) {
				p.fail("%s leaves %d session actions outstanding", s.op, len(p.role.word)-phase)
				return nil
			}
			if s.op == "become" {
				push(&roleBody{op: "become", call: p.destination(env, s.value)})
			} else {
				resources := p.role.Program.Resources
				if len(s.releases) != len(resources) {
					p.fail("close needs %d releases in declaration order, got %d", len(resources), len(s.releases))
					return nil
				}
				for i, r := range resources {
					if s.releases[i] != r.Name {
						p.fail("release %d requires %q, found %q", i+1, r.Name, s.releases[i])
						return nil
					}
				}
				push(&roleBody{op: "finish"})
			}
		}
	}
	return first
}
