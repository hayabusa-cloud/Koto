// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"slices"

	"code.hybscloud.com/koto/internal/lang"
)

// sourceCursor keeps the selected source path and its graph address. It is
// development-time replay state, not part of generated execution.
type sourceCursor struct {
	program       lang.Program
	tree, current *lang.Tree
	code          []lang.Instruction
	position      int
	committed     []lang.Action
}

func newCursor(e lang.Endpoint) (*sourceCursor, lang.BranchResult, error) {
	p := e.Program
	c := &sourceCursor{program: p}
	if e.Image == nil && !p.Extended() {
		out, err := lang.Check(p)
		return c, lang.BranchResult{Type: p.Result.Type, Residual: out}, err
	}
	tree, out, err := e.Elaborate()
	if err != nil {
		return nil, out, err
	}
	c.tree, c.current = tree, tree
	c.code = e.Graph(tree)
	return c, out, nil
}

func (c *sourceCursor) done() bool {
	if c.current != nil {
		return c.current.Kind == "return"
	}
	return c.position == len(c.program.Actions)
}

func (c *sourceCursor) action() lang.Action {
	if c.current != nil {
		return c.current.Action
	}
	return c.program.Actions[c.position]
}

func (c *sourceCursor) commit(value bool) {
	c.committed = append(c.committed, c.action())
	if c.current == nil {
		c.position++
		return
	}
	if c.current.Kind == "receive" && !value {
		c.position = c.code[c.position].No
		c.current = c.current.No
	} else {
		c.position = c.code[c.position].Next
		c.current = c.current.Next
	}
}

func (c *sourceCursor) depth() int {
	if c.tree != nil {
		return treeDepth(c.tree)
	}
	return len(c.program.Actions)
}

func (c *sourceCursor) remaining() int {
	if c.current != nil {
		return treeDepth(c.current)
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

func treeDepth(node *lang.Tree) int {
	if node.Kind == "return" {
		return 0
	}
	if node.Kind == "receive" && node.Next != node.No {
		return 1 + max(treeDepth(node.Next), treeDepth(node.No))
	}
	return 1 + treeDepth(node.Next)
}
