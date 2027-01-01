// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"maps"
	"slices"
	"text/scanner"
)

// MaxBranchNodes bounds cold elaboration and generated graph size.
const MaxBranchNodes = 4096

var errBranchBudget = fmt.Errorf("finite branching exceeds the %d-node elaboration budget", MaxBranchNodes)

// Tree is a closed finite program. A successful Boolean receive selects a
// child. Both edges can point to the same continuation.
type Tree struct {
	Kind      string
	Action    Action
	Value     Value
	Next, No  *Tree
	replyUsed bool // the source specialization has two arms even if they coincide
	pruned    bool // at the root, the certificate erases unused scalar definitions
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

func (p Program) extended() bool {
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

// PositionAfter locates the next source action after a checked prefix.
// Each committed poll contributes one bit. Only a named receive reads it.
// Equal continuations can share a graph address even when their lines differ.
func (p Program) PositionAfter(replies []bool) scanner.Position {
	env := make(map[string]Value)
	for {
		for _, a := range p.Actions {
			switch a.Kind {
			case "move":
				continue
			case "let":
				env[a.Bind] = a.Value.eval(env)
				continue
			}
			if len(replies) == 0 {
				return a.Position
			}
			if a.Kind == "recv" && a.Bind != "" {
				env[a.Bind] = Value{Type: a.Payload, Bool: replies[0]}
			}
			replies = replies[1:]
		}
		if p.Choice == nil {
			return p.ResultPosition
		}
		if p.Choice.Condition.eval(env).Bool {
			p = p.Choice.Yes
		} else {
			p = p.Choice.No
		}
	}
}

// Direct returns the straight-line program after erasing checked ownership
// moves. The admitted tree supplies the selected physical release operands.
func (p Program) Direct(tree *Tree) (Program, bool) {
	if !p.extended() {
		return p, true
	}
	if p.Choice != nil || !slices.ContainsFunc(p.Actions, func(a Action) bool { return a.Kind == "move" }) {
		return p, false
	}
	direct := p
	direct.Actions = slices.DeleteFunc(slices.Clone(p.Actions), func(a Action) bool { return a.Kind == "move" })
	if direct.extended() {
		return p, false
	}
	for i := range direct.Actions {
		direct.Actions[i] = tree.Action
		tree = tree.Next
	}
	return direct, true
}

type continuation struct {
	owners []int
	tree   *Tree
}

type receiveCut struct {
	live    []string
	byValue map[string][]continuation
}

// At one lexical point each name has a fixed type. Only Bool can vary.
// Take the key before the false arm mutates the specialization environment.
func (c *receiveCut) key(env map[string]Value) string {
	bits := make([]byte, (len(c.live)+7)/8)
	for i, name := range c.live {
		if env[name].Bool {
			bits[i/8] |= 1 << (i % 8)
		}
	}
	return string(bits)
}

// Work backwards from observable uses. A dead definition makes no demands
// on earlier bindings. Only live Boolean replies need separate continuations.
func liveBindings(p *Program) (map[*Action]bool, map[*Action]*receiveCut) {
	dead := make(map[*Action]bool)
	cuts := make(map[*Action]*receiveCut)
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
	var visit func(*Program) map[string]bool
	visit = func(body *Program) map[string]bool {
		names := make(map[string]bool)
		if c := body.Choice; c != nil {
			names = visit(&c.Yes)
			maps.Copy(names, visit(&c.No))
			readValue(c.Condition, names)
		} else {
			readValue(body.Result, names)
		}
		for i := len(body.Actions) - 1; i >= 0; i-- {
			a := &body.Actions[i]
			switch a.Kind {
			case "recv":
				used := names[a.Bind]
				delete(names, a.Bind)
				if used && a.Payload == Bool {
					// Every visit uses the same order for the incoming values.
					cuts[a] = &receiveCut{live: slices.Collect(maps.Keys(names))}
				}
			case "let":
				if !names[a.Bind] {
					dead[a] = true
					continue
				}
				delete(names, a.Bind)
				readValue(a.Value, names)
			case "send":
				readValue(a.Value, names)
			}
			if a.renaming != nil {
				readValue(a.renaming.test, names)
			}
		}
		return names
	}
	visit(p)
	return dead, cuts
}

// elaborate checks the surface branches before specializing immutable values.
// Even a statically unselected branch must satisfy the shared contract.
func (p Program) elaborate() (*Tree, BranchResult, error) {
	out, err := checkBranches(p)
	if err != nil {
		return nil, BranchResult{}, err
	}
	tree, err := specializeBranches(&p)
	return tree, out, err
}

func specializeBranches(p *Program) (*Tree, error) {
	dead, cuts := liveBindings(p)
	type entry struct {
		op        Instruction
		next, no  *Tree
		replyUsed bool
	}
	seen := make(map[entry]*Tree)
	intern := func(t *Tree) (*Tree, error) {
		key := entry{t.instruction(), t.Next, t.No, t.replyUsed}
		if old := seen[key]; old != nil {
			return old, nil
		}
		if len(seen) == MaxBranchNodes {
			return nil, errBranchBudget
		}
		seen[key] = t
		return t, nil
	}
	forks := 0
	var build func(*Program, int, map[string]Value, []int, int) (*Tree, error)
	build = func(body *Program, index int, env map[string]Value, owners []int, depth int) (result *Tree, err error) {
		for index < len(body.Actions) {
			a := body.Actions[index]
			if a.Kind != "let" && a.Kind != "move" {
				break
			}
			if a.Kind == "let" && !dead[&body.Actions[index]] {
				env[a.Bind] = a.Value.eval(env)
			}
			if a.renaming != nil && !a.renaming.test.eval(env).Bool {
				owners = a.renaming.apply(owners)
			}
			index++
		}
		if index == len(body.Actions) && body.Choice != nil {
			choice := body.Choice
			selected := &choice.No
			if choice.Condition.eval(env).Bool {
				selected = &choice.Yes
			}
			return build(selected, 0, env, owners, depth)
		}
		if depth == MaxBranchNodes {
			return nil, errBranchBudget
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
				cut := cuts[&body.Actions[index]]
				if cut == nil {
					// Keep the poll and share its successor across both replies.
					tail, err := build(body, index+1, env, owners, depth+1)
					if err != nil {
						return nil, err
					}
					node.Next, node.No = tail, tail
					return intern(node)
				}
				// Only an earlier fork can reach this receive more than once.
				if forks != 0 {
					key := cut.key(env)
					saved := cut.byValue[key]
					for _, entry := range saved {
						if slices.Equal(entry.owners, owners) {
							return entry.tree, nil
						}
					}
					// Owner permutations produce new slices. A cached tree keeps
					// the physical release operands for this immutable assignment.
					defer func() {
						if err == nil {
							if cut.byValue == nil {
								cut.byValue = make(map[string][]continuation)
							}
							cut.byValue[key] = append(saved, continuation{owners, result})
						}
					}()
				}
				forks++
				if forks > MaxBranchNodes {
					return nil, errBranchBudget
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
	tree, err := build(p, 0, map[string]Value{}, owners, 0)
	if err == nil {
		tree.pruned = len(dead) != 0
	}
	return tree, err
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
				kind, problem := a.Value.typeOf(env)
				if problem != nil {
					return BranchResult{}, problem.at(a.Position)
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
			kind, problem := choice.Condition.typeOf(env)
			if problem != nil {
				return BranchResult{}, problem.at(choice.Position)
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
		kind, problem := body.Result.typeOf(env)
		if problem != nil {
			return BranchResult{}, problem.at(body.ResultPosition)
		}
		residual, err := p.ResidualAfter(path)
		return BranchResult{kind, residual}, err
	}
	names := make([]string, len(p.Resources))
	env := make(map[string]Type, len(p.Resources))
	for i, resource := range p.Resources {
		names[i] = resource.Name
		env[resource.Name] = ownedType
	}
	return walk(p, nil, env, names)
}

type layoutSizes struct{ shared, height int }

// The residual proof shares each unused reply. Count this syntax separately
// from the number of instructions in the compiled graph.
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
		if p.sharedReply() {
			no.shared = 0
		}
		n := layoutSizes{min(MaxBranchNodes+1, 1+yes.shared+no.shared), 1 + max(yes.height, no.height)}
		counts[p] = n
		return n
	}
	return size(t)
}

// Depth is the maximum number of committed actions before a return.
func (t *Tree) Depth() int { return t.layoutSizes().height - 1 }

// NeedsIndexedProof reports whether to check the graph by instruction address.
func (t *Tree) NeedsIndexedProof() bool { return t.layoutSizes().shared > MaxBranchNodes }

// RequiredBindings lists each host method once, in first-use order. A checked
// graph supplies the physical operands after specialization and ownership moves.
// Only a straight-line source without a graph uses its actions directly.
func (p Program) RequiredBindings(graph []Instruction) []string {
	keys := []string{}
	seen := make(map[string]bool)
	add := func(a Action) {
		key := p.BindingKey(a)
		if !seen[key] {
			keys = append(keys, key)
			seen[key] = true
		}
	}
	if graph == nil {
		for _, a := range p.Actions {
			add(a)
		}
	} else {
		for _, row := range graph {
			if row.Kind != "return" {
				add(row.Action)
			}
		}
	}
	return keys
}
