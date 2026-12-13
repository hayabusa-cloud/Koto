// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	_ "embed"
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

//go:embed clauses.lean.txt
var clauseLaws string

//go:embed branches.lean.txt
var branchLaws string

//go:embed guard.lean.txt
var guardLaws string

type enqueue struct {
	position int
	value    lang.Value
}

// The past fixes how many earlier sends have already been consumed.
func pendingSends(n, focus int, held []fifoTurn) [][]enqueue {
	queues := make([][]enqueue, n)
	positions := make([]int, n)
	for _, e := range held {
		positions[e.actor]++
		switch {
		case e.operation == "send" && e.peer == focus:
			queues[e.actor] = append(queues[e.actor], enqueue{positions[e.actor], e.value})
		case e.operation == "receive" && e.actor == focus:
			queues[e.peer] = queues[e.peer][1:]
		}
	}
	return queues
}

// Emit a single capped run per pending send. Lean derives the formula
// from both residuals and checks the evidence for every atom it uses.
func writeBranchRuns(b *strings.Builder, net network, c cutSpec, focus int, held []fifoTurn) {
	var arms strings.Builder
	for sender, sends := range pendingSends(len(net.roles), focus, held) {
		for _, send := range sends {
			k := send.position
			trace := net.startFIFO().runWithin(c.width, map[int]int{focus: c.positions[focus], sender: k - 1})
			name := fmt.Sprintf("missing%d_%d", sender, k)
			writeTurns(b, name, trace)
			fmt.Fprintf(&arms, "  | %d, %d => %s\n", sender, k, name)
		}
	}
	b.WriteString("def missing : RoleFormula.Evidence initial.size := fun i k =>\n  match i.val, k with\n")
	b.WriteString(arms.String())
	b.WriteString("  | _, _ => []\n")
}

type pivot struct{ sender, position int }

// Find one distinguishing experiment at the lower corner. Its first
// conflict with the actual sends suggests a split. Zero position means
// the same experiment survives even at the greatest reachable cut.
// Lean checks both leaves independently of this search.
func difference(a, b *lang.Tree, peers []int, queues [][]enqueue, lo, top []int) (pivot, bool) {
	if a.Kind == "return" || b.Kind == "return" {
		return pivot{}, a.Kind != b.Kind || a.Value != b.Value
	}
	if !sameAction(a.Action, b.Action) {
		return pivot{}, true
	}
	switch a.Action.Kind {
	case "send":
		return difference(a.Next, b.Next, peers[1:], queues, lo, top)
	case "recv":
		i := peers[0]
		q := queues[i]
		var send enqueue
		if len(q) != 0 {
			send = q[0]
			queues[i] = q[1:]
			defer func() { queues[i] = q }()
		}
		// The real head is fixed below lo, optional up to top, and
		// unconstrained beyond top. Prefer the branch allowed at top.
		available := send.position != 0 && send.position <= top[i]
		fixed := available && send.position <= lo[i]
		if available && send.value.Type != a.Action.Payload {
			if fixed {
				return pivot{}, false
			}
			return pivot{i, send.position}, true
		}
		advance := func(t *lang.Tree, bit bool) *lang.Tree {
			if t.Kind == "receive" && !bit {
				return t.No
			}
			return t.Next
		}
		try := func(bit bool) (pivot, bool) {
			return difference(advance(a, bit), advance(b, bit), peers[1:], queues, lo, top)
		}
		bit := available && send.value.Bool
		first, different := try(bit)
		if different || fixed || (advance(a, true) == advance(a, false) && advance(b, true) == advance(b, false)) {
			return first, different
		}
		next, different := try(!bit)
		if different && available {
			return pivot{i, send.position}, true
		}
		return next, different
	default:
		return difference(a.Next, b.Next, peers, queues, lo, top)
	}
}

func writeGuard(b *strings.Builder, net network, c cutSpec, focus int, held []fifoTurn, candidate *lang.Tree) {
	n := len(net.roles)
	queues := pendingSends(n, focus, held)
	lo, hi := make([]int, n), make([]int, n)
	for _, e := range held {
		hi[e.actor]++
	}
	lo[focus] = c.positions[focus]
	last := 0
	var plan func() string
	plan = func() string {
		left := make(map[int]int, n)
		for i, limit := range hi {
			left[i] = limit
		}
		state := net.startFIFO()
		trace := state.runWithin(c.width, left)
		top := make([]int, n)
		for _, e := range trace {
			top[e.actor]++
		}
		terminal := func() string {
			name := fmt.Sprintf("bounded%d", last)
			last++
			writeTurns(b, name, trace)
			return "(.last " + name + ")"
		}
		for i := range lo {
			if top[i] < lo[i] {
				return terminal()
			}
		}
		old := state.roles[focus]
		p, differs := difference(old.node, candidate, old.peers, queues, lo, top)
		if !differs {
			return ".clear"
		}
		if p.position == 0 {
			return terminal()
		}
		i := p.sender
		l, h := lo[i], hi[i]
		hi[i] = p.position - 1
		without := plan()
		hi[i], lo[i] = h, p.position
		with := plan()
		lo[i] = l
		return fmt.Sprintf("(.split %d %d %s %s)", i, p.position-1, without, with)
	}
	fmt.Fprintf(b, "def partition : RoleGuard.Plan initial.size := %s\n", plan())
}
