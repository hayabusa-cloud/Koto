// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"
)

// Role entries are keyed by data as well as control. Revisiting a label with
// a different score or owner must not silently reuse the old continuation.
type roleEntry struct {
	label int
	args  []bool
	pc    int
}

func (r *Role) EntryCount() int { return len(r.entries) }

// WireActions is the number of committed wire actions per complete turn.
// Closing and releasing the frame are charged separately on terminal exits.
func (r *Role) WireActions() int {
	n := 0
	for _, m := range r.word {
		n += m.kind.width
	}
	return n
}

// ReadRole recognizes a recurring role in source or an endpoint image.
func ReadRole(path string, data []byte) (*Role, error) {
	if isImage(path, data) {
		if tag, _ := imageHeader(data); tag != imageFormat {
			return nil, nil
		}
	}
	s, err := openEndpoint(path, data)
	if err != nil || s.input.text != "role" {
		return nil, err
	}
	return s.role()
}

func (s endpointSource) role() (*Role, error) {
	if s.rows == nil && !utf8.ValidString(s.source) {
		return nil, fmt.Errorf("%s: invalid UTF-8 in role", s.path)
	}
	syntax, err := parseRoleSyntax(s.input)
	if err != nil {
		return nil, err
	}
	r, err := syntax.elaborate(s.source)
	if err != nil {
		return nil, err
	}
	if err = r.lower(); err != nil {
		return nil, err
	}
	r.Program.GoHost = s.input.goHost
	if rows := s.rows; rows != nil {
		// A smaller image must reproduce the entire compact layout.
		// Neither layout takes addresses or transitions on trust.
		if len(rows) < len(r.Code) {
			r = r.Compact()
		}
		if len(rows) != len(r.Code) {
			return nil, fmt.Errorf("%s: expected %d reachable role instructions", s.path, len(r.Code))
		}
		for pc, row := range rows {
			args, _ := row.([]any)
			i, err := decodeInstruction(args, r.Program.Resources, len(rows))
			if err != nil || !sameInstruction(i, r.Code[pc]) {
				return nil, fmt.Errorf("%s: IR instruction %d differs from the recurring role", s.path, pc)
			}
		}
		r.Image = true
	}
	return r, nil
}

func (r *Role) lower() error {
	type key struct {
		label int
		args  string
	}
	seen := make(map[key]int)
	reserve := func() (int, error) {
		pc := len(r.Code)
		if pc == MaxBranchNodes {
			return 0, fmt.Errorf("role exceeds the %d-instruction specialization budget", MaxBranchNodes)
		}
		r.Code = append(r.Code, Instruction{})
		r.positions = append(r.positions, nil)
		return pc, nil
	}
	entry := func(c *roleCall, env []bool) (int, error) {
		var args []bool
		var bits strings.Builder
		for _, v := range c.args {
			for _, b := range v.bits {
				x := b.eval(env)
				args = append(args, x)
				if x {
					bits.WriteByte('1')
				} else {
					bits.WriteByte('0')
				}
			}
		}
		k := key{c.label, bits.String()}
		if pc, ok := seen[k]; ok {
			return pc, nil
		}
		state := r.states[c.label]
		if !state.invariant.eval(args) {
			return 0, fmt.Errorf("%s: invariant of %s fails for (%s)", c.pos, c.name, describeFields(state.params, args))
		}
		pc, err := reserve()
		if err != nil {
			return 0, err
		}
		seen[k] = pc
		r.entries = append(r.entries, roleEntry{c.label, args, pc})
		return pc, nil
	}
	if _, err := entry(r.start, nil); err != nil {
		return err
	}
	var build func(*roleBody, []bool, int) (int, error)
	build = func(b *roleBody, env []bool, pc int) (int, error) {
		for b.op == "bind" || b.op == "branch" {
			if b.op == "bind" {
				env = append(env, b.bit.eval(env))
				b = b.next
			} else if b.bit.eval(env) {
				b = b.next
			} else {
				b = b.no
			}
		}
		if b.op == "become" {
			return entry(b.call, env)
		}
		if pc < 0 {
			var err error
			pc, err = reserve()
			if err != nil {
				return 0, err
			}
		}
		r.positions[pc] = &b.pos
		if b.op == "finish" {
			pos := pc
			action := Action{Kind: "close"}
			for i := 0; ; i++ {
				n, err := reserve()
				if err != nil {
					return 0, err
				}
				r.Code[pos] = Instruction{Kind: "action", Action: action, Next: n}
				pos = n
				if i == len(r.Program.Resources) {
					break
				}
				r.positions[pos] = &b.releases[i].pos
				action = Action{Kind: "release", Resource: i}
			}
			r.Code[pos] = Instruction{Kind: "return", Value: Value{Type: Unit}}
			return pc, nil
		}
		var row Instruction
		var err error
		if b.op == "recv" {
			row.Kind = "receive"
			row.Action = Action{Kind: "recv", Payload: Bool}
			row.Next, err = build(b.next, append(env, true), -1)
			if err == nil {
				row.No, err = build(b.next, append(env, false), -1)
			}
		} else {
			row.Kind = "action"
			row.Action = Action{Kind: "send", Value: Value{Type: Bool, Bool: b.bit.eval(env)}}
			row.Next, err = build(b.next, env, -1)
		}
		r.Code[pc] = row
		return pc, err
	}
	// Reserve the entry before expanding a turn. A later back edge is a
	// reference to that address, never a recursive traversal of the graph.
	for i := 0; i < len(r.entries); i++ {
		e := r.entries[i]
		if _, err := build(r.states[e.label].body, slices.Clip(e.args), e.pc); err != nil {
			return err
		}
	}
	// Lean independently derives the minimum from the first source turn.
	starts := make([]bool, len(r.Code))
	for _, e := range r.entries {
		starts[e.pc] = true
	}
	r.MaxSilent = 1 // initial call
	for _, row := range r.Code {
		if row.Kind == "return" {
			continue
		}
		restarts := starts[row.Next] || row.Kind == "receive" && starts[row.No]
		r.MaxSilent = max(r.MaxSilent, row.silentSteps(restarts))
	}
	return nil
}

func (i Instruction) silentSteps(restarts bool) int {
	n := 1 // Substitute the committed result.
	if i.Kind == "receive" {
		n++ // Test the bit.
	}
	if restarts {
		n++ // Call the next state.
	}
	return n
}

// SilentExample explains a rejected limit. The fixed wire word makes the
// first turn sufficient (Proof/RoleMinimum.lean). Follow individual edges
// since only one answer to a receive may start another turn.
func (r *Role) SilentExample() string {
	if r.layout != nil {
		return r.layout.full.SilentExample()
	}
	if r.MaxSilent == 1 {
		return fmt.Sprintf("Starting %s takes one reduction before the first poll.", r.start.name)
	}
	entry := make(map[int]string, len(r.entries))
	for _, e := range r.entries {
		entry[e.pc] = r.states[e.label].name
	}
	last := r.WireActions()
	var walk func(int, int, []bool) string
	walk = func(pc, action int, inputs []bool) string {
		row := r.Code[pc]
		for _, bit := range []bool{true, false} {
			bits := inputs
			if row.Kind == "receive" {
				bits = append(bits, bit)
			} else if !bit {
				break
			}
			next := row.successor(bit)
			state, restarts := entry[next]
			if row.silentSteps(restarts) == r.MaxSilent {
				if row.Kind != "receive" {
					return fmt.Sprintf("Wire action %d of the first turn binds the send result and enters %s.", action, state)
				}
				return r.receiveExample(action, bits, state)
			}
			if action < last {
				if example := walk(next, action+1, bits); example != "" {
					return example
				}
			}
		}
		return ""
	}
	return walk(0, 1, nil)
}

func (r *Role) receiveExample(action int, bits []bool, state string) string {
	var b strings.Builder
	fmt.Fprintf(&b, "With received bits %v, wire action %d of the first turn binds the bit", bits, action)
	if state == "" {
		b.WriteString(" and tests it.")
	} else {
		fmt.Fprintf(&b, ", tests it and enters %s.", state)
	}

	// Sends count toward the message number but consume no input bits.
	for i, msg := range r.word {
		if len(bits) == 0 {
			break
		}
		if msg.send {
			continue
		}
		n := min(msg.kind.width, len(bits))
		if msg.kind != roleBool {
			fmt.Fprintf(&b, "\n  Message %d includes %s.", i+1, msg.kind.describeWire(0, bits[:n]))
		}
		bits = bits[n:]
	}
	return b.String()
}
