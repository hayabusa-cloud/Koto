// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"maps"
	"slices"
)

// MaxBranchNodes bounds cold elaboration and generated graph size.
const MaxBranchNodes = 4096

// Tree is a closed finite program. A successful Boolean receive selects a
// child. Both edges can point to the same continuation.
type Tree struct {
	Kind      string
	Action    Action
	Value     Value
	Next, No  *Tree
	replyUsed bool // the source specialization has two arms even if they coincide
}

func (t *Tree) sharedReply() bool { return t.Next == t.No && !t.replyUsed }

type BranchResult struct {
	Type Type
	Residual
}

func (r BranchResult) equal(s BranchResult) bool {
	return r.Type == s.Type && r.HasSession == s.HasSession &&
		slices.Equal(r.Resources, s.Resources) && slices.Equal(r.Session, s.Session)
}

// Instruction is a first-order control-graph instruction, recovered separately
// from emitted Go before its correspondence is checked in Lean.
type Instruction struct {
	Kind     string
	Action   Action
	Value    Value
	Next, No int
}

func reserved(name string) bool {
	switch name {
	case "resource", "session", "send", "recv", "as", "close", "release", "return", "if", "else", "true", "false", "Unit", "Bool", "end", "none":
		return true
	}
	return false
}

func (p Program) Extended() bool {
	if p.Choice != nil || p.Result.Name != "" || p.Result.choice != nil {
		return true
	}
	for _, a := range p.Actions {
		if a.Bind != "" || a.Value.Name != "" || a.Value.choice != nil {
			return true
		}
	}
	return false
}

// Direct returns the straight-line program after erasing checked ownership
// moves. The admitted tree supplies the selected physical release operands.
func (p Program) Direct(tree *Tree) (Program, bool) {
	if !p.Extended() {
		return p, true
	}
	if p.Choice != nil || !slices.ContainsFunc(p.Actions, func(a Action) bool { return a.Kind == "move" }) {
		return p, false
	}
	direct := p
	direct.Actions = slices.DeleteFunc(slices.Clone(p.Actions), func(a Action) bool { return a.Kind == "move" })
	if direct.Extended() {
		return p, false
	}
	for i := range direct.Actions {
		direct.Actions[i] = tree.Action
		tree = tree.Next
	}
	return direct, true
}

// unusedReceives computes lexical support backwards, before branching on values.
func unusedReceives(p Program) map[*Action]bool {
	unused := make(map[*Action]bool)
	var readValue func(Value, map[string]bool)
	readValue = func(v Value, names map[string]bool) {
		if c := v.choice; c != nil {
			readValue(c.test, names)
			readValue(c.yes, names)
			readValue(c.no, names)
		} else if v.Name != "" {
			names[v.Name] = true
		}
	}
	var visit func(Program) map[string]bool
	visit = func(body Program) map[string]bool {
		names := make(map[string]bool)
		if c := body.Choice; c != nil {
			names = visit(c.Yes)
			maps.Copy(names, visit(c.No))
			readValue(c.Condition, names)
		} else {
			readValue(body.Result, names)
		}
		for i := len(body.Actions) - 1; i >= 0; i-- {
			a := &body.Actions[i]
			if a.Kind == "recv" && a.Bind != "" && a.Payload == Bool && !names[a.Bind] {
				unused[a] = true
			}
			if a.Kind == "recv" || a.Kind == "let" {
				delete(names, a.Bind)
			}
			if a.Kind == "send" || a.Kind == "let" {
				readValue(a.Value, names)
			}
			if a.renaming != nil {
				readValue(a.renaming.test, names)
			}
		}
		return names
	}
	visit(p)
	return unused
}

// Elaborate checks the surface branches before specializing immutable values.
// Even a statically unselected branch must satisfy the shared contract.
func Elaborate(p Program) (*Tree, BranchResult, error) {
	out, err := checkBranches(p)
	if err != nil {
		return nil, BranchResult{}, err
	}
	unused := unusedReceives(p)
	type entry struct {
		op        Instruction
		next, no  *Tree
		replyUsed bool
	}
	seen := make(map[entry]*Tree)
	budget := func() error {
		return fmt.Errorf("finite branching exceeds the %d-node elaboration budget", MaxBranchNodes)
	}
	intern := func(t *Tree) (*Tree, error) {
		key := entry{t.instruction(), t.Next, t.No, t.replyUsed}
		if old := seen[key]; old != nil {
			return old, nil
		}
		if len(seen) == MaxBranchNodes {
			return nil, budget()
		}
		seen[key] = t
		return t, nil
	}
	forks := 0
	var build func(Program, int, map[string]Value, []int, int) (*Tree, error)
	build = func(body Program, index int, env map[string]Value, owners []int, depth int) (*Tree, error) {
		for index < len(body.Actions) {
			a := body.Actions[index]
			if a.Kind != "let" && a.Kind != "move" {
				break
			}
			if a.Kind == "let" {
				env[a.Bind] = a.Value.eval(env)
			}
			if a.renaming != nil && !a.renaming.test.eval(env).Bool {
				owners = a.renaming.apply(owners)
			}
			index++
		}
		if index == len(body.Actions) && body.Choice != nil {
			choice := body.Choice
			selected := choice.No
			if choice.Condition.eval(env).Bool {
				selected = choice.Yes
			}
			return build(selected, 0, env, owners, depth)
		}
		if depth == MaxBranchNodes {
			return nil, budget()
		}
		if index == len(body.Actions) {
			return intern(&Tree{Kind: "return", Value: body.Result.eval(env)})
		}
		a := body.Actions[index]
		a.operand = ""
		node := &Tree{Kind: "action", Action: a}
		if a.Kind == "send" {
			node.Action.Value = a.Value.eval(env)
		} else if a.Kind == "release" {
			node.Action.Resource = owners[a.Resource]
		}
		if a.Bind != "" {
			node.Action.Bind = ""
			if a.Payload == Bool {
				node.Kind = "receive"
				if unused[&body.Actions[index]] {
					tail, err := build(body, index+1, env, owners, depth+1)
					if err != nil {
						return nil, err
					}
					node.Next, node.No = tail, tail
					return intern(node)
				}
				forks++
				if forks > MaxBranchNodes {
					return nil, budget()
				}
				node.replyUsed = true
				yes := maps.Clone(env)
				yes[a.Bind] = Value{Type: Bool, Bool: true}
				tail, err := build(body, index+1, yes, owners, depth+1)
				if err != nil {
					return nil, err
				}
				node.Next = tail
				env[a.Bind] = Value{Type: Bool}
				node.No, err = build(body, index+1, env, owners, depth+1)
				if err != nil {
					return nil, err
				}
				return intern(node)
			}
			env = maps.Clone(env)
			env[a.Bind] = Value{Type: Unit}
		}
		tail, err := build(body, index+1, env, owners, depth+1)
		if err != nil {
			return nil, err
		}
		node.Next = tail
		return intern(node)
	}
	owners := make([]int, len(p.Resources))
	for i := range owners {
		owners[i] = i
	}
	root, err := build(p, 0, map[string]Value{}, owners, 0)
	return root, out, err
}

func checkBranches(p Program) (BranchResult, error) {
	var walk func(Program, []Action, map[string]Type, []string) (BranchResult, error)
	walk = func(body Program, prefix []Action, inherited map[string]Type, incoming []string) (BranchResult, error) {
		env := maps.Clone(inherited)
		owners := slices.Clone(incoming)
		path := slices.Clone(prefix)
		for _, a := range body.Actions {
			if _, exists := env[a.Bind]; a.Bind != "" && exists {
				return BranchResult{}, fmt.Errorf("%s: value %q is already bound", a.Position, a.Bind)
			}
			if a.Kind == "move" || a.Kind == "release" {
				if a.Resource < 0 || a.Resource >= len(owners) {
					return BranchResult{}, fmt.Errorf("%s: unknown resource index %d", a.Position, a.Resource)
				}
				name := p.resourceName(a)
				if a.Kind == "move" {
					name = a.Value.Name
				}
				active := owners[a.Resource]
				if active == "" {
					return BranchResult{}, fmt.Errorf("%s: resource %q was already released", a.Position, p.Resources[a.Resource].Name)
				}
				if name != active {
					return BranchResult{}, fmt.Errorf("%s: resource %q moved to %q", a.Position, name, active)
				}
				owners[a.Resource] = a.Bind
				if a.Kind == "move" {
					env[a.Bind] = ownedType
					continue
				}
			}
			if a.Kind == "send" || a.Kind == "let" {
				kind, err := a.Value.typeOf(env)
				if err != nil {
					return BranchResult{}, fmt.Errorf("%s: %w", a.Position, err)
				}
				if a.Kind == "let" {
					env[a.Bind] = kind
					continue
				}
				a.Value = Value{Type: kind}
			}
			if a.Bind != "" {
				env[a.Bind] = a.Payload
				a.Bind = ""
			}
			path = append(path, a)
		}
		if choice := body.Choice; choice != nil {
			kind, err := choice.Condition.typeOf(env)
			if err != nil {
				return BranchResult{}, fmt.Errorf("%s: %w", choice.Position, err)
			}
			if kind != Bool {
				return BranchResult{}, fmt.Errorf("%s: if requires Bool", choice.Position)
			}
			yes, err := walk(choice.Yes, path, env, owners)
			if err != nil {
				return BranchResult{}, err
			}
			no, err := walk(choice.No, path, env, owners)
			if err != nil {
				return BranchResult{}, err
			}
			if !yes.equal(no) {
				return BranchResult{}, fmt.Errorf("%s: branches must have the same result type and residual resource/session obligations", choice.Position)
			}
			return yes, nil
		}
		for i, name := range owners {
			if name != "" && name != p.Resources[i].Name {
				return BranchResult{}, fmt.Errorf("%s: local resource %q still owns %q at return", body.ResultPosition, name, p.Resources[i].Name)
			}
		}
		kind, err := body.Result.typeOf(env)
		if err != nil {
			return BranchResult{}, fmt.Errorf("%s: %w", body.ResultPosition, err)
		}
		leaf := p
		leaf.Actions, leaf.Result, leaf.Choice = path, Value{Type: kind}, nil
		residual, err := checkLinear(leaf)
		return BranchResult{kind, residual}, err
	}
	names := make([]string, len(p.Resources))
	for i, resource := range p.Resources {
		names[i] = resource.Name
	}
	return walk(p, nil, map[string]Type{}, names)
}

type layoutSizes struct{ full, shared int }

// The original layout only shares a lexically unused Boolean reply. Bound
// both traversals before choosing the representation of addresses or evidence.
func (t *Tree) layoutSizes() layoutSizes {
	counts := make(map[*Tree]layoutSizes)
	var size func(*Tree) layoutSizes
	size = func(p *Tree) layoutSizes {
		if p == nil {
			return layoutSizes{}
		}
		if n, ok := counts[p]; ok {
			return n
		}
		yes, no := size(p.Next), size(p.No)
		full := min(MaxBranchNodes+1, 1+yes.full+no.full)
		if p.sharedReply() {
			no.shared = 0
		}
		n := layoutSizes{full, min(MaxBranchNodes+1, 1+yes.shared+no.shared)}
		counts[p] = n
		return n
	}
	return size(t)
}

// NeedsIndexedProof reports whether even sharing unused replies would overflow
// the bound on the explicitly rendered residual.
func (t *Tree) NeedsIndexedProof() bool { return t.layoutSizes().shared > MaxBranchNodes }

func (t *Tree) Lower() []Instruction {
	// Existing source traces name preorder addresses. Keep that layout whenever
	// it fits, including the established layout for unused Boolean receives.
	n := t.layoutSizes()
	if n.shared > MaxBranchNodes {
		return t.Compact()
	}
	share := n.full > MaxBranchNodes
	var code []Instruction
	var emit func(*Tree) int
	emit = func(tree *Tree) int {
		pc := len(code)
		code = append(code, Instruction{Kind: tree.Kind, Action: tree.Action, Value: tree.Value})
		if tree.Next != nil {
			next := emit(tree.Next)
			code[pc].Next = next
		}
		if tree.No != nil {
			if share && tree.sharedReply() {
				code[pc].No = code[pc].Next
			} else {
				no := emit(tree.No)
				code[pc].No = no
			}
		}
		return pc
	}
	emit(t)
	return code
}

func (p Program) ResolvedActions() ([]Action, error) {
	if !p.Extended() {
		return p.Actions, nil
	}
	tree, _, err := Elaborate(p)
	if err != nil {
		return nil, err
	}
	var actions []Action
	for _, instruction := range tree.Lower() {
		if instruction.Kind != "return" {
			actions = append(actions, instruction.Action)
		}
	}
	return actions, nil
}
