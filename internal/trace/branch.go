// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"slices"

	"code.hybscloud.com/koto/internal/lang"
)

// Physical branch traces retain the source tree for diagnostics and proofs.
// Recurring roles and cutover replay follow the checked instructions directly.
type sourceCursor struct {
	program       lang.Program
	tree, current *lang.Tree
	code          []lang.Instruction
	position      int
	committed     []lang.Action
}

func newCursor(e lang.Endpoint, edit bool) (*sourceCursor, lang.BranchResult, error) {
	check := e.Check
	if edit {
		// Even a straight-line source needs a named checkpoint and a graph.
		check = e.Elaborate
	}
	tree, out, err := check()
	if err != nil {
		return nil, out, err
	}
	return &sourceCursor{program: e.Program, tree: tree, current: tree, code: e.Graph(tree)}, out, nil
}

func (c *sourceCursor) done() bool {
	if c.code != nil {
		return c.code[c.position].Kind == "return"
	}
	return c.position == len(c.program.Actions)
}

// A receive can request the same payload with or without binding its value.
type pollSite struct {
	action *lang.Action
	binds  bool
}

func (c *sourceCursor) offerAt(pc int) pollSite {
	switch {
	case c.code == nil && pc >= 0 && pc < len(c.program.Actions):
		return pollSite{action: &c.program.Actions[pc]}
	case pc >= 0 && pc < len(c.code) && c.code[pc].Kind != "return":
		return pollSite{action: &c.code[pc].Action, binds: c.code[pc].Kind == "receive"}
	default:
		return pollSite{}
	}
}

func (c *sourceCursor) action() *lang.Action {
	// The closed tree supplies the physical release operand. A shared
	// suffix can represent several source positions.
	if c.current != nil {
		return &c.current.Action
	}
	return c.offerAt(c.position).action
}

func (c *sourceCursor) commit(value bool) {
	if c.code == nil {
		c.position++
		c.committed = c.program.Actions[:c.position]
		return
	}
	if c.current != nil {
		c.committed = append(c.committed, c.current.Action)
	}
	row := c.code[c.position]
	if row.Kind == "receive" && !value {
		c.position = row.No
		if c.current != nil {
			c.current = c.current.No
		}
	} else {
		c.position = row.Next
		if c.current != nil {
			c.current = c.current.Next
		}
	}
}

func (c *sourceCursor) depth() int {
	if c.tree != nil {
		return c.tree.Depth()
	}
	return len(c.program.Actions)
}

func (c *sourceCursor) remaining() int {
	if c.current != nil {
		return c.current.Depth()
	}
	return len(c.program.Actions) - c.position
}

func (c *sourceCursor) firstReleases(held []lang.Resource) []int {
	var slots []int
	if len(held) == 0 {
		return slots
	}
	hit := func(a lang.Action) bool {
		if a.Kind != "release" || !slices.Contains(held, c.program.Resources[a.Resource]) {
			return false
		}
		if !slices.Contains(slots, a.Resource) {
			slots = append(slots, a.Resource)
		}
		return true
	}
	if c.tree == nil {
		for _, a := range c.program.Actions[c.position:] {
			if hit(a) {
				break
			}
		}
		return slots
	}
	// Every path reaching a given address has passed no earlier hit for this
	// key. Its remaining first releases can therefore be visited once.
	seen := make([]bool, len(c.code))
	var visit func(int)
	visit = func(pc int) {
		for !seen[pc] {
			seen[pc] = true
			row := c.code[pc]
			if row.Kind == "return" || hit(row.Action) {
				return
			}
			if row.Kind == "receive" {
				visit(row.Next)
				pc = row.No
			} else {
				pc = row.Next
			}
		}
	}
	visit(c.position)
	return slots
}
