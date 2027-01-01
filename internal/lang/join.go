// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"maps"
	"slices"
	"text/scanner"
)

type parameter struct {
	name string
	kind Type // Unit, Bool, fd or buffer
}

func (p parameter) owner() bool { return p.kind == "fd" || p.kind == "buffer" }

// Each vector is evaluated in the predecessor's scope. Both enter one body.
type argumentJoin struct {
	params    []parameter
	condition Value
	yes, no   []Value
	body      Program
	position  scanner.Position
}

func (p *parser) argumentJoin(owners map[string]int, pos scanner.Position) *argumentJoin {
	j := &argumentJoin{position: pos}
	inner := maps.Clone(owners)
	names := make(map[string]bool)
	p.expect("(")
	for p.err == nil {
		name := p.bindingName("let (")
		if names[name] {
			p.fail("join parameter %q is already bound", name)
		}
		names[name] = true
		p.expect(":")
		f := parameter{name, Type(p.text)}
		if f.owner() {
			inner[name] = -1 // resolved separately at each incoming edge
		} else if f.kind != Bool && f.kind != Unit {
			p.fail("expected Unit, Bool, fd, or buffer in join parameter")
		}
		p.next()
		j.params = append(j.params, f)
		if p.text != "," {
			break
		}
		p.next()
	}
	p.expect(")")
	p.expect("=")
	p.expect("if")
	j.condition = p.value()
	j.yes = p.joinEdge(j.params)
	p.expect("else")
	j.no = p.joinEdge(j.params)
	p.expect(";")
	j.body = p.body(inner)
	return j
}

func (p *parser) joinEdge(ps []parameter) []Value {
	p.expect("{")
	p.expect("(")
	args := make([]Value, 0, len(ps))
	for i, f := range ps {
		if i != 0 {
			p.expect(",")
		}
		if f.owner() {
			if p.tok != scanner.Ident {
				p.fail("expected an owned name for %q", f.name)
			}
			args = append(args, Value{Name: p.text})
			p.next()
		} else {
			args = append(args, p.value())
		}
	}
	p.expect(")")
	p.expect("}")
	return args
}

func (p Program) hasJoin() bool {
	return p.join != nil || p.Choice != nil && (p.Choice.Yes.hasJoin() || p.Choice.No.hasJoin())
}

type joinScope struct {
	scalars map[string]Type
	owners  map[string]int
}

func (s joinScope) clone() joinScope {
	return joinScope{maps.Clone(s.scalars), maps.Clone(s.owners)}
}

// Read all operands before the new names become available. The ordinary
// all-arm ownership checker subsequently checks liveness and every scope exit.
func (j *argumentJoin) bindings(s joinScope, args []Value, declarations []Resource) ([]Action, error) {
	bindings := make([]Action, 0, len(j.params))
	for i, f := range j.params {
		a := Action{Kind: "let", Bind: f.name, Value: args[i], Position: j.position}
		if f.owner() {
			id, ok := s.owners[a.Value.Name]
			if !ok || declarations[id].Kind != string(f.kind) {
				return nil, fmt.Errorf("%s: argument %q for %q requires an owned %s", j.position, a.Value.Name, f.name, f.kind)
			}
			a.Kind, a.Resource = "move", id
		} else {
			ty, problem := a.Value.typeOf(s.scalars)
			if problem != nil {
				return nil, fmt.Errorf("%s: argument for %q: %w", problem.operand.position(j.position), f.name, problem.cause)
			}
			if ty != f.kind {
				return nil, fmt.Errorf("%s: argument for %q has type %s, expected %s", j.position, f.name, ty, f.kind)
			}
		}
		bindings = append(bindings, a)
	}
	return bindings, nil
}

func (s joinScope) bind(a Action) error {
	switch a.Kind {
	case "move":
		s.owners[a.Bind] = a.Resource
		s.scalars[a.Bind] = ownedType
	case "let":
		ty, problem := a.Value.typeOf(s.scalars)
		if problem != nil {
			return problem.at(a.Position)
		}
		s.scalars[a.Bind] = ty
	case "recv":
		if a.Bind != "" {
			s.scalars[a.Bind] = a.Payload
		}
	}
	return nil
}

// A permutation translates the true edge's physical slots to those of the
// false edge. Always read from the old assignment, including on a cycle.
type ownerPermutation struct {
	test  Value
	pairs [][2]int
}

func (p *ownerPermutation) apply(old []int) []int {
	result := slices.Clone(old)
	for _, pair := range p.pairs {
		result[pair[0]] = old[pair[1]]
	}
	return result
}

// Both vectors have been checked in the predecessor scope. Two permutations
// of the same live names give the same lexical context in the body. Retain the
// physical difference on its first move and select scalars in the usual way.
func (j *argumentJoin) selectCommonArguments(left, right []Action) bool {
	first := -1
	for i, f := range j.params {
		if f.owner() && left[i].Value.Name != right[i].Value.Name {
			first = i
			break
		}
	}
	if first >= 0 {
		names := make(map[string]bool)
		for i, f := range j.params {
			if f.owner() {
				names[left[i].Value.Name] = true
			}
		}
		change := &ownerPermutation{test: j.condition}
		for i, f := range j.params {
			if !f.owner() {
				continue
			}
			src := right[i].Value.Name
			if !names[src] {
				return false
			}
			delete(names, src)
			if left[i].Resource != right[i].Resource {
				change.pairs = append(change.pairs, [2]int{left[i].Resource, right[i].Resource})
			}
		}
		left[first].renaming = change
	}
	for i, f := range j.params {
		switch f.kind {
		case Unit:
			left[i].Value = Value{Type: Unit}
		case Bool:
			left[i].Value = choose(j.condition, left[i].Value, right[i].Value)
		}
	}
	return true
}

func (p Program) expandJoins() (Program, error) {
	initial := joinScope{map[string]Type{}, map[string]int{}}
	for _, d := range p.Resources {
		initial.owners[d.Name] = d.ID
		initial.scalars[d.Name] = ownedType
	}
	remaining := MaxBranchNodes
	var expand func(Program, joinScope, []Action) (Program, error)
	expand = func(raw Program, s joinScope, bindings []Action) (Program, error) {
		out := raw
		out.Actions, out.join = nil, nil
		var branch *Choice
		var left, right []Action
		for {
			remaining -= 1 + len(raw.Actions) + len(bindings)
			if remaining < 0 {
				return Program{}, fmt.Errorf("finite join expansion exceeds the %d-node elaboration budget", MaxBranchNodes)
			}
			for _, a := range bindings {
				if err := s.bind(a); err != nil {
					return Program{}, err
				}
				out.Actions = append(out.Actions, a)
			}
			for _, a := range raw.Actions {
				switch a.Kind {
				case "release":
					a.Resource = s.owners[p.resourceName(a)]
				case "move":
					a.Resource = s.owners[a.Value.Name]
				}
				if err := s.bind(a); err != nil {
					return Program{}, err
				}
				out.Actions = append(out.Actions, a)
			}
			j := raw.join
			if j == nil {
				branch = raw.Choice
				out.Result, out.ResultPosition = raw.Result, raw.ResultPosition
				break
			}
			ty, problem := j.condition.typeOf(s.scalars)
			if problem != nil {
				return Program{}, problem.at(j.position)
			}
			if ty != Bool {
				return Program{}, fmt.Errorf("%s: if requires Bool", j.position)
			}
			var err error
			left, err = j.bindings(s, j.yes, p.Resources)
			if err != nil {
				return Program{}, err
			}
			right, err = j.bindings(s, j.no, p.Resources)
			if err != nil {
				return Program{}, err
			}
			if !j.selectCommonArguments(left, right) {
				branch = &Choice{j.condition, j.body, j.body, j.position}
				break
			}
			bindings, raw = left, j.body
			left, right = nil, nil
		}
		if branch != nil {
			yes, err := expand(branch.Yes, s.clone(), left)
			if err != nil {
				return Program{}, err
			}
			no, err := expand(branch.No, s, right)
			if err != nil {
				return Program{}, err
			}
			out.Choice = &Choice{branch.Condition, yes, no, branch.Position}
		}
		return out, nil
	}
	out, err := expand(p, initial, nil)
	if err != nil {
		return Program{}, err
	}
	out.authored = &p
	return out, nil
}
