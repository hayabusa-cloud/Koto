// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"encoding/json"
	"fmt"
	"path/filepath"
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

// ReadRole recognizes the role form in source and in the source field of
// an endpoint image. Other inputs stay with their existing readers.
func ReadRole(path string, data []byte) (*Role, error) {
	src := data
	image := filepath.Ext(path) == ".kir" || path == "-" && bytes.HasPrefix(bytes.TrimSpace(data), []byte("["))
	if image {
		d := json.NewDecoder(bytes.NewReader(data))
		tok, err := d.Token()
		var version, source string
		if err != nil || tok != json.Delim('[') || d.Decode(&version) != nil || version != imageFormat || d.Decode(&source) != nil {
			return nil, nil
		}
		src = []byte(source)
	}
	input := newParser(path, bytes.NewReader(src))
	if input.text != "role" {
		return nil, nil
	}
	if !utf8.Valid(data) {
		return nil, fmt.Errorf("%s: invalid UTF-8 in role", path)
	}
	syntax, err := parseRoleSyntax(input)
	if err != nil {
		return nil, err
	}
	r, err := syntax.elaborate(src)
	if err != nil {
		return nil, err
	}
	if err = r.lower(); err != nil {
		return nil, err
	}
	if image {
		// The role layout is canonical. Compare decoded rows, so whitespace
		// and the JSON escaping of source bytes are immaterial.
		_, rows, err := imageParts(path, data)
		if err != nil {
			return nil, err
		}
		if len(rows) != len(r.Code) {
			return nil, fmt.Errorf("%s: expected %d reachable role instructions", path, len(r.Code))
		}
		for pc, row := range rows {
			args, _ := row.([]any)
			i, err := decodeInstruction(args, r.Program.Resources, len(rows))
			if err != nil || i != r.Code[pc] {
				return nil, fmt.Errorf("%s: IR instruction %d differs from the recurring role", path, pc)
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
	for _, row := range r.Code {
		if row.Kind != "return" {
			r.Program.Actions = append(r.Program.Actions, row.Action)
		}
	}
	return nil
}
