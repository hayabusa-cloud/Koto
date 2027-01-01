// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"errors"
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func (r *portRole) pendingCall() string {
	a := r.Code[r.address]
	key := a.Key()
	if a.Op == "delegate" || a.Op == "accept" {
		key += " (" + a.Slot.Kind + ")"
	}
	return fmt.Sprintf("%s[%d] %s", r.Role.Name, r.address, key)
}

func portMismatch(r, s *portRole) error {
	msg := fmt.Sprintf("%s and %s disagree on protocol", r.pendingCall(), s.pendingCall())
	a, b := r.Code[r.address], s.Code[s.address]
	if a.Op == "send" && b.Op == "recv" && a.Type == b.Type {
		msg += "\n  " + schemaDifference(r, s, a.Type)
	}
	return errors.New(msg)
}

// Each member refers to an earlier declaration. Searching backward and
// keeping only that prefix visits each declaration at most once per role.
func declaration(types []lang.Data, name string) (lang.Data, []lang.Data) {
	i := len(types) - 1
	for types[i].Name != name {
		i--
	}
	return types[i], types[:i]
}

// The linker has already rejected two schemas with the same name. Follow
// the first unequal dependency, skipping shared subtrees by schema identity.
func schemaDifference(r, s *portRole, name string) string {
	left, right := r.Types, s.Types
	a, b := r.Role.Name, s.Role.Name
	var path strings.Builder
descend:
	for {
		var x, y lang.Data
		x, left = declaration(left, name)
		y, right = declaration(right, name)
		path.WriteString(name)
		if x.Product != y.Product {
			if x.Product {
				a, b = b, a
			}
			return fmt.Sprintf("%s is a sum in %s and a product in %s", path.String(), a, b)
		}
		member := "constructor"
		if x.Product {
			member = "field"
		}
		n := min(len(x.Members), len(y.Members))
		for i := range n {
			u, v := x.Members[i], y.Members[i]
			if u.Name != v.Name {
				return fmt.Sprintf("%s %s %d is %s in %s and %s in %s", path.String(), member, i+1, u.Name, a, v.Name, b)
			}
			if u.Type != v.Type {
				return fmt.Sprintf("%s.%s has type %s in %s and %s in %s", path.String(), u.Name, u.Type, a, v.Type, b)
			}
			if r.Schema(u.Type) != s.Schema(v.Type) {
				fmt.Fprintf(&path, ".%s -> ", u.Name)
				name = u.Type
				continue descend
			}
		}
		// Equal prefixes of unequal schemas leave one extra member.
		if len(x.Members) == n {
			x, a = y, b
		}
		return fmt.Sprintf("%s has an extra %s %s in %s", path.String(), member, x.Members[n].Name, a)
	}
}

// After a pass without progress every unfinished role waits for exactly
// one peer. Show one obstruction, omitting roles that merely lead to it.
func blockedPorts(rs []portRole) error {
	i := 0
	for rs[i].peer() < 0 {
		i++
	}
	seen := make(map[int]int)
	var path []int
	for {
		if start, ok := seen[i]; ok {
			var msg strings.Builder
			msg.WriteString("protocol rendezvous blocked by a cycle")
			for _, j := range path[start:] {
				fmt.Fprintf(&msg, "\n  %s waits for %s", rs[j].pendingCall(), rs[rs[j].peer()].Role.Name)
			}
			return errors.New(msg.String())
		}
		seen[i] = len(path)
		path = append(path, i)
		j := rs[i].peer()
		if rs[j].peer() < 0 {
			return fmt.Errorf("protocol rendezvous blocked\n  %s waits for %s, which has returned", rs[i].pendingCall(), rs[j].Role.Name)
		}
		i = j
	}
}
