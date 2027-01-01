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
	Program      Program // resources, session, result and embedded host
	Code         []Instruction
	MaxSilent    int // largest number of consecutive kernel reductions
	Image        bool
	Contract     *ServiceReport
	word         []roleMessage
	start        *roleCall
	states       []roleState
	entries      []roleEntry
	layout       *roleLayout
	positions    []*scanner.Position
	service      *service
	required     *Role
	reductions   []reduction
}

// PollPosition locates a poll in the source, including source embedded in an
// image. Relocation compares the executable instructions without these spans.
func (r *Role) PollPosition(pc int) scanner.Position {
	if at := r.positions[pc]; at != nil {
		return *at
	}
	return scanner.Position{} // return has no poll
}

type roleMessage struct {
	send bool
	kind *roleType
}

// Word gives peer inference and its Lean witness the same message keys.
// Only the chosen route expands each message into ordered bit transfers.
func (r *Role) Word() []SessionAction {
	word := make([]SessionAction, len(r.word))
	for i, m := range r.word {
		word[i] = SessionAction{Send: m.send, Type: Type(m.kind.messageKey())}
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
		msg.kind.walkLeaves(msg.kind.name, offset, func(f roleField, at int) {
			out = append(out, WireField{i, msg.send, f.name, f.kind.name, at, f.kind.width, f.kind.cases})
		})
		offset += msg.kind.width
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
	pos      scanner.Position
	bit      *bitExpr
	next, no *roleBody
	call     *roleCall
	releases []releaseSyntax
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

	joinBalanced bool
}

func (p *roleChecker) fail(format string, args ...any) {
	if p.err == nil {
		p.err = fmt.Errorf("%s: %s", p.pos, fmt.Sprintf(format, args...))
	}
}

func (s *roleSyntax) elaborate(source string) (*Role, error) {
	r, err := s.tryReductions(source, false)
	// Keep a successful plan and its certificate. If one occurrence
	// shrank first, the two operands may now have a common tree.
	if limit, ok := err.(*roleExpansion); ok && limit.canJoin() {
		return s.tryReductions(source, true)
	}
	return r, err
}

func (s *roleSyntax) tryReductions(source string, joinBalanced bool) (*Role, error) {
	plan := make(map[int]comparisonCheck)
	var originalLimit *roleExpr
	for {
		r, err := s.check(source, plan, joinBalanced)
		limit, ok := err.(*roleExpansion)
		if !ok {
			return r, err
		}
		// Restoring a helper can recover a comparison in its caller.
		// Reconsider it only if the resulting tree still does not fit.
		if limit.tree.retry(plan, sharedArms) || limit.tree.retry(plan, rebuiltArms) {
			continue
		}
		// A projection can erase the last labeled conditional.
		if !s.restoreCalls(limit.expr, plan) {
			return nil, err
		}
		// Keep the original certificate when the whole source fits.
		// Only a second overflow calls for a mix of the two plans.
		if originalLimit == nil {
			original, reason := s.check(source, nil, joinBalanced)
			blocked, overflow := reason.(*roleExpansion)
			if !overflow {
				return original, reason
			}
			originalLimit = blocked.expr
		}
		// Restoring all callees of this same source occurrence would
		// reproduce the overflow we already saw.
		if limit.expr == originalLimit {
			return nil, err
		}
	}
}

func (s *roleSyntax) check(source string, plan map[int]comparisonCheck, joinBalanced bool) (*Role, error) {
	r := &Role{Name: s.name, Source: source}
	p := roleChecker{
		role:      r,
		names:     make(map[string]int),
		types:     map[string]*roleType{"Bool": roleBool},
		constants: roleEnv{"false": boolean(literal(false)), "true": boolean(literal(true))},
		functions: make(map[string]roleFunction),

		joinBalanced: joinBalanced,
	}
	for id, d := range s.decls {
		p.pos = d.pos
		if d.name != "" {
			p.fresh(d.name)
		}
		switch d.op {
		case "type":
			p.declareType(d)
		case "fn":
			p.declareFunction(d)
		case "reduce", "reduceFn":
			p.reduce(d, id, plan)
		case "resource":
			id := len(r.Program.Resources)
			p.names[d.name] = id
			r.Program.Resources = append(r.Program.Resources, Resource{d.kind, d.name, id})
		}
		if p.err != nil {
			return nil, p.err
		}
	}
	if s.serve != nil {
		if err := p.serve(s.serve); err != nil {
			return nil, err
		}
	} else if err := p.states(s); err != nil {
		return nil, err
	}
	r.Program.Result = Value{Type: Unit}
	r.Program.HasSession = true
	return r, nil
}

func (p *roleChecker) states(s *roleSyntax) error {
	r := p.role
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
		return p.err
	}
	for _, call := range p.calls {
		label, ok := labels[call.name]
		if !ok {
			return fmt.Errorf("%s: unknown state %q", call.pos, call.name)
		}
		if err := checkArgs(call.name, r.states[label].params, call.args); err != nil {
			return fmt.Errorf("%s: %w", call.pos, err)
		}
		call.label = label
	}
	return nil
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
					push(&roleBody{op: "recv", pos: s.pos})
				}
			} else {
				v := p.expr(env, s.value)
				t = v.kind
				for _, b := range v.bits {
					push(&roleBody{op: "send", pos: s.pos, bit: b})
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
				for i, release := range s.releases {
					if release.name != resources[i].Name {
						p.pos = release.pos
						p.fail("release %d requires %q, found %q", i+1, resources[i].Name, release.name)
						return nil
					}
				}
				push(&roleBody{op: "finish", pos: s.pos, releases: s.releases})
			}
		}
	}
	return first
}
