// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import "slices"

// roleLayout is proof data. Only the remapped instructions reach a worker.
type roleLayout struct {
	full  *Role
	ids   []int // original address to compact address
	reps  []int // first original address in each class
	depth int
}

// Expansion retains distinct source branches for trace diagnostics.
func (r *Role) Expansion() *Role {
	if r.layout != nil {
		return r.layout.full
	}
	return r
}

// Address maps an instruction in the expansion to its installed address.
func (r *Role) Address(pc int) int {
	if r.layout != nil {
		return r.layout.ids[pc]
	}
	return pc
}

func representatives[T any](layout *roleLayout, full []T) []T {
	out := make([]T, len(layout.reps))
	for i, pc := range layout.reps {
		out[i] = full[pc]
	}
	return out
}

// Only an entry can have a back edge in the expanded graph. Every entry
// starts a fresh turn. Cleanup follows the final wire slot.
func (r *Role) phases() []int {
	width := r.WireActions()
	phases := make([]int, len(r.Code))
	for pc, row := range r.Code {
		if row.Kind == "receive" || row.Action.Kind == "send" {
			next := (phases[pc] + 1) % width
			phases[row.Next] = next
			if row.Kind == "receive" {
				phases[row.No] = next
			}
		}
	}
	return phases
}

func bitKey(bits []bool) string {
	key := make([]byte, len(bits))
	for i, bit := range bits {
		if bit {
			key[i] = 1
		}
	}
	return string(key)
}

// Group addresses by the offer and the host's observations. A service
// cursor already determines the wire position and also survives a change
// of service logic, even when two future wire traces happen to agree.
func (r *Role) observations() []int {
	type observation struct {
		offer       Instruction
		phase       int
		writing     bool
		state, bits string
	}
	var labels []serviceCursor
	var phases []int
	if r.service != nil {
		labels = r.serviceLabels()
	} else {
		phases = r.phases()
	}
	seen := make(map[observation]int)
	heads := make([]int, len(r.Code))
	for pc, row := range r.Code {
		key := observation{offer: offered(row)}
		if labels != nil {
			c := labels[pc]
			key.writing, key.state, key.bits = c.writing, bitKey(c.state), bitKey(c.bits)
		} else {
			key.phase = phases[pc]
		}
		id, ok := seen[key]
		if !ok {
			id = len(seen)
			seen[key] = id
		}
		heads[pc] = id
	}
	return heads
}

// Compact shares addresses with identical observations after every poll
// sequence. Number each partition by first occurrence so address zero stays
// the entry and the same source always gives the same checked image.
func (r *Role) Compact() *Role {
	if r.layout != nil {
		return r
	}
	type signature struct{ head, yes, no int }
	heads := r.observations()
	ids := slices.Clone(heads)
	next := make([]int, len(ids))
	reps := make([]int, 0, len(ids))
	seen := make(map[signature]int)
	depth := 1 // The first observation already distinguishes the heads.
	for {
		clear(seen)
		reps = reps[:0]
		for pc, row := range r.Code {
			key := signature{head: heads[pc]}
			if row.Kind != "return" {
				key.yes = ids[row.Next]
				key.no = ids[row.successor(false)]
			}
			id, ok := seen[key]
			if !ok {
				id = len(reps)
				seen[key] = id
				reps = append(reps, pc)
			}
			next[pc] = id
		}
		if len(reps) == len(ids) {
			return r
		}
		if slices.Equal(ids, next) {
			break
		}
		depth++
		ids, next = next, ids
	}

	out := *r
	out.layout = &roleLayout{r, ids, reps, depth}
	out.Code = representatives(out.layout, r.Code)
	out.positions = representatives(out.layout, r.positions)
	out.entries = slices.Clone(r.entries)
	for k, e := range out.entries {
		out.entries[k].pc = ids[e.pc]
	}
	for i := range out.Code {
		row := &out.Code[i]
		if row.Kind == "return" {
			continue
		}
		row.Next = ids[row.Next]
		if row.Kind == "receive" {
			row.No = ids[row.No]
		}
	}
	return &out
}
