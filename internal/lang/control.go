// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"maps"
	"text/scanner"
)

// Each control form binds its answer in next. For a shift, next is the
// captured context and body is the clause running outside that context.
type control struct {
	kind, bind, name string
	pos              scanner.Position
	arg              Value
	body, next       Program
	hole             *scalar
}

// Recognize control words only where the following token distinguishes
// them from ordinary scalar or resource names. Return forms are tail binds.
func (p *parser) controlBinding(kind, bind string, pos scanner.Position, owners map[string]int) *control {
	c := &control{kind: kind, bind: bind, pos: pos}
	switch kind {
	case "reset":
		if p.text != "{" {
			return nil
		}
	case "shift", "resume":
		if p.tok != scanner.Ident {
			return nil
		}
		c.name = p.bindingName(kind)
	default:
		return nil
	}
	if kind == "resume" {
		p.expect("(")
		c.arg = p.value()
		p.expect(")")
	} else {
		p.expect("{")
		p.depth++
		c.body = p.body(owners)
		p.depth--
		p.expect("}")
	}
	p.expect(";")
	if bind == "" {
		c.bind = fmt.Sprintf("$return%d", pos.Offset)
		c.next = Program{Result: Value{Name: c.bind}, ResultPosition: pos}
	} else {
		c.next = p.body(owners)
	}
	return c
}

func (p Program) hasControl() bool {
	return p.control != nil || p.join != nil && p.join.body.hasControl() ||
		p.Choice != nil && (p.Choice.Yes.hasControl() || p.Choice.No.hasControl())
}

// A resumption constrains the input of a suffix whose result constrains the
// resumption itself. The only type equations are equalities of scalar types.
type scalar struct {
	kind Type
	link *scalar
}

func (s *scalar) root() *scalar {
	for s.link != nil {
		s = s.link
	}
	return s
}

func (s *scalar) unify(t *scalar, pos scanner.Position) error {
	s, t = s.root(), t.root()
	if s == t {
		return nil
	}
	if s.kind != "" && t.kind != "" && s.kind != t.kind {
		return fmt.Errorf("%s: expected %s, found %s", pos, t.kind, s.kind)
	}
	if s.kind == "" {
		s.link = t
	} else {
		t.link = s
	}
	return nil
}

type local struct {
	name string
	ty   *scalar // nil reserves a resource or a continuation
}

type locals map[string]local

func (env locals) add(name *string, ty *scalar, pos scanner.Position, inner bool) error {
	if _, exists := env[*name]; exists {
		return fmt.Errorf("%s: name %q is already bound", pos, *name)
	}
	key := *name
	if inner {
		// A return from a captured block can enter a disjoint lexical scope
		// using the same spelling. '$' cannot occur in an authored identifier.
		*name = fmt.Sprintf("%s$%d", key, pos.Offset)
	}
	env[key] = local{*name, ty}
	return nil
}

// Resolve operands in the original scope, before any continuation is erased.
// Rebuild choices since equality operands may share their subexpressions.
func (env locals) check(v *Value, want *scalar, pos scanner.Position) error {
	if c := v.choice; c != nil {
		copy := *c
		for _, part := range []*Value{&copy.test, &copy.yes, &copy.no} {
			if err := env.check(part, &scalar{kind: Bool}, pos); err != nil {
				return err
			}
		}
		v.choice = &copy
		return (&scalar{kind: Bool}).unify(want, pos)
	}
	if v.Name == "" {
		return (&scalar{kind: v.Type}).unify(want, pos)
	}
	pos = v.position(pos)
	b, ok := env[v.Name]
	if !ok {
		return fmt.Errorf("%s: unbound value %q", pos, v.Name)
	}
	if b.ty == nil {
		return fmt.Errorf("%s: %q is not a scalar value", pos, v.Name)
	}
	v.Name = b.name
	return b.ty.unify(want, pos)
}

type promptScope struct {
	inner bool
	live  *control
	spent bool
}

// A finite session action always changes the frontier. Both arms must be
// quiet even if specialization would later select a constant branch.
func (p Program) quiet() bool {
	for _, a := range p.Actions {
		if a.Kind != "let" {
			return false
		}
	}
	switch {
	case p.control != nil:
		return p.control.body.quiet() && p.control.next.quiet()
	case p.join != nil:
		return p.join.body.quiet()
	case p.Choice != nil:
		return p.Choice.Yes.quiet() && p.Choice.No.quiet()
	}
	return true
}

func (p *Program) scope(env locals, m promptScope, answer *scalar) error {
	for i := range p.Actions {
		a := &p.Actions[i]
		ty := &scalar{kind: a.Payload}
		switch a.Kind {
		case "move", "release":
			if m.inner {
				return fmt.Errorf("%s: reset must leave ownership unchanged", a.Position)
			}
			ty = nil
		case "let", "send":
			if err := env.check(&a.Value, ty, a.Position); err != nil {
				return err
			}
		}
		if a.Bind != "" {
			if err := env.add(&a.Bind, ty, a.Position, m.inner); err != nil {
				return err
			}
		}
	}
	if j := p.join; j != nil {
		if err := env.check(&j.condition, &scalar{kind: Bool}, j.position); err != nil {
			return err
		}
		for i, f := range j.params {
			if f.owner() {
				if m.inner {
					return fmt.Errorf("%s: reset must leave ownership unchanged", j.position)
				}
				continue
			}
			for _, v := range []*Value{&j.yes[i], &j.no[i]} {
				if err := env.check(v, &scalar{kind: f.kind}, j.position); err != nil {
					return err
				}
			}
		}
		for i, f := range j.params {
			var ty *scalar
			if !f.owner() {
				ty = &scalar{kind: f.kind}
			}
			if err := env.add(&j.params[i].name, ty, j.position, m.inner); err != nil {
				return err
			}
		}
		return j.body.scope(env, m, answer)
	}
	if b := p.Choice; b != nil {
		if err := env.check(&b.Condition, &scalar{kind: Bool}, b.Position); err != nil {
			return err
		}
		if err := b.Yes.scope(maps.Clone(env), m, answer); err != nil {
			return err
		}
		return b.No.scope(env, m, answer)
	}
	if c := p.control; c != nil {
		return c.scope(env, m, answer)
	}
	if m.live != nil && !m.spent && !m.live.next.quiet() {
		return fmt.Errorf("%s: cannot discard %q with pending session work", p.ResultPosition, m.live.name)
	}
	return env.check(&p.Result, answer, p.ResultPosition)
}

func (c *control) scope(env locals, m promptScope, answer *scalar) error {
	ty := new(scalar)
	switch c.kind {
	case "reset":
		if err := c.body.scope(maps.Clone(env), promptScope{inner: true}, ty); err != nil {
			return err
		}
	case "shift":
		if !m.inner || m.live != nil {
			return fmt.Errorf("%s: shift requires an enclosing reset", c.pos)
		}
		c.hole = ty
		clause := maps.Clone(env)
		if err := clause.add(&c.name, nil, c.pos, false); err != nil {
			return err
		}
		if err := c.body.scope(clause, promptScope{inner: true, live: c}, answer); err != nil {
			return err
		}
	case "resume":
		if m.live == nil || m.live.name != c.name {
			return fmt.Errorf("%s: no continuation %q in this clause", c.pos, c.name)
		}
		if m.spent {
			return fmt.Errorf("%s: continuation %q already resumed", c.pos, c.name)
		}
		if err := env.check(&c.arg, m.live.hole, c.pos); err != nil {
			return err
		}
		m.spent = true
		ty = answer
	}
	if err := env.add(&c.bind, ty, c.pos, m.inner); err != nil {
		return err
	}
	return c.next.scope(env, m, answer)
}

// A return frame restores the surrounding clause and the rest of its code.
// These frames exist only during elaboration.
type returnFrame struct {
	call  *control
	live  *control
	outer *returnFrame
}

func (p Program) expandControl() (Program, error) {
	env := make(locals)
	for _, r := range p.Resources {
		env[r.Name] = local{name: r.Name}
	}
	if err := p.scope(env, promptScope{}, new(scalar)); err != nil {
		return Program{}, err
	}
	remaining := MaxBranchNodes
	var expand func(Program, *control, *returnFrame) (Program, error)
	expand = func(raw Program, live *control, frame *returnFrame) (Program, error) {
		var out Program
		for {
			remaining -= len(raw.Actions) + 1
			if remaining < 0 {
				return Program{}, fmt.Errorf("delimited control exceeds the %d-node elaboration budget", MaxBranchNodes)
			}
			out.Actions = append(out.Actions, raw.Actions...)
			if b := raw.Choice; b != nil {
				choice := *b
				var err error
				choice.Yes, err = expand(b.Yes, live, frame)
				if err != nil {
					return Program{}, err
				}
				choice.No, err = expand(b.No, live, frame)
				out.Choice = &choice
				return out, err
			}
			if j := raw.join; j != nil {
				join := *j
				var err error
				join.body, err = expand(j.body, live, frame)
				out.join = &join
				return out, err
			}
			if c := raw.control; c != nil {
				switch c.kind {
				case "reset":
					frame = &returnFrame{c, live, frame}
					raw, live = c.body, nil
				case "shift":
					raw, live = c.body, c
				case "resume":
					out.Actions = append(out.Actions, Action{Kind: "let", Bind: live.bind, Value: c.arg, Position: c.pos})
					frame = &returnFrame{c, nil, frame}
					raw, live = live.next, nil
				}
				continue
			}
			if frame == nil {
				out.Result, out.ResultPosition = raw.Result, raw.ResultPosition
				return out, nil
			}
			out.Actions = append(out.Actions, Action{Kind: "let", Bind: frame.call.bind, Value: raw.Result, Position: raw.ResultPosition})
			raw, live, frame = frame.call.next, frame.live, frame.outer
		}
	}
	q, err := expand(p, nil, nil)
	if err != nil {
		return Program{}, err
	}
	q.Resources, q.Session, q.HasSession, q.GoHost = p.Resources, p.Session, p.HasSession, p.GoHost
	if q.hasJoin() {
		q, err = q.expandJoins()
	}
	q.authored = &p
	return q, err
}
