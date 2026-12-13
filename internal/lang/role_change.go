// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"reflect"
	"slices"
	"strings"
)

type rolePair struct {
	left, right int
}

type arrival struct {
	rolePair
	via     int
	bit     bool
	yes, no int
	parents []int
	unsafe  bool
}

// Common histories are a least fixed point. Preservation of all continuations
// is a greatest fixed point on the same product. A mismatch invalidates all
// of its predecessors, including those reached through a different cycle.
// Return the rejected indices in discovery order so a predecessor can
// cite a strictly earlier failure.
func (r *Role) arrivals(next *Role) ([]arrival, []int, error) {
	if !reflect.DeepEqual(r.word, next.word) || !slices.Equal(r.Program.Resources, next.Program.Resources) {
		return nil, nil, fmt.Errorf("replacement changes the recurring wire schema or resource bindings")
	}
	pairs := []arrival{{via: -1}}
	seen := map[rolePair]int{{0, 0}: 0}
	var bad []int
	for i := 0; i < len(pairs); i++ {
		a, b := r.Code[pairs[i].left], next.Code[pairs[i].right]
		if offered(a) != offered(b) {
			pairs[i].unsafe = true
			bad = append(bad, i)
			continue
		}
		if a.Kind == "return" {
			pairs[i].yes, pairs[i].no = i, i
			continue
		}
		for _, bit := range []bool{true, false} {
			if !bit && a.Kind != "receive" {
				break
			}
			key := rolePair{a.Next, b.Next}
			if !bit {
				key = rolePair{a.No, b.No}
			}
			j, found := seen[key]
			if !found {
				if len(pairs) == MaxBranchNodes {
					return nil, nil, fmt.Errorf("role product exceeds %d pairs", MaxBranchNodes)
				}
				j = len(pairs)
				seen[key] = j
				pairs = append(pairs, arrival{rolePair: key, via: i, bit: bit})
			}
			pairs[j].parents = append(pairs[j].parents, i)
			if bit {
				pairs[i].yes = j
			}
			pairs[i].no = j // The bit is irrelevant except at a receive.
		}
	}
	for i := 0; i < len(bad); i++ {
		for _, parent := range pairs[bad[i]].parents {
			if !pairs[parent].unsafe {
				pairs[parent].unsafe = true
				bad = append(bad, parent)
			}
		}
	}
	return pairs, bad, nil
}

func writeArrival(b *strings.Builder, pairs []arrival, j int) {
	var path []bool
	for pairs[j].via >= 0 {
		path = append(path, pairs[j].bit)
		j = pairs[j].via
	}
	slices.Reverse(path)
	b.WriteByte('[')
	for k, bit := range path {
		if k != 0 {
			b.WriteString(", ")
		}
		fmt.Fprint(b, bit)
	}
	b.WriteByte(']')
}

func (r *Role) checkFile(b *strings.Builder, name, path string) {
	if r.Image {
		fmt.Fprintf(b, "  let _ ← Koto.EndpointImage.replay %s.witness %s.code [%s]\n", name, name, path)
	} else {
		fmt.Fprintf(b, "  Koto.EndpointImage.checkSource %s.witness %s\n", name, path)
	}
}

// RoleRelocation derives a resume table or a single destination (pc >= 0).
// The Lean companion checks both input roles and the exact domain of the table.
func (r *Role) RoleRelocation(next *Role, pc int) (int, string, error) {
	if pc >= len(r.Code) {
		return 0, "", fmt.Errorf("old address %d is outside the role", pc)
	}
	pairs, bad, err := r.arrivals(next)
	if err != nil {
		return 0, "", err
	}
	rows := slices.Repeat([]int{-1}, len(r.Code))
	var b strings.Builder
	b.WriteString("import Proof.RoleChange\n" + roleHeader)
	r.writeFacts(&b, "Old", r.Code)
	next.writeFacts(&b, "New", next.Code)
	b.WriteString("def relation : Change.Relation := [")
	sep := ""
	for i, p := range pairs {
		if p.unsafe {
			continue
		}
		if rows[p.left] == -1 {
			rows[p.left] = i
		}
		fmt.Fprintf(&b, "%s(%d, %d)", sep, p.left, p.right)
		sep = ", "
	}
	// In Lean each rejected pair may only use the tail of this list.
	b.WriteString("]\ndef rejected : Change.Relation := [")
	sep = ""
	for _, j := range slices.Backward(bad) {
		p := pairs[j]
		fmt.Fprintf(&b, "%s(%d, %d)", sep, p.left, p.right)
		sep = ", "
	}
	b.WriteString("]\ndef rows : List Change.Row := [")
	for i, j := range rows {
		if i != 0 {
			b.WriteString(", ")
		}
		if j < 0 {
			b.WriteString("none")
			continue
		}
		fmt.Fprintf(&b, "some (%d, ", pairs[j].right)
		writeArrival(&b, pairs, j)
		b.WriteByte(')')
	}
	b.WriteString(`]
theorem certified : Change.check Old.code New.code relation rows rejected = true := by decide +kernel
theorem safe {i j path} (h : rows[i]? = some (some (j,path))) :
    Change.arrive Old.code New.code (0,0) path = some (i,j) ∧
    ∀ qs, ∃ ops u v, run (target Old.code) i qs = some (ops,u) ∧
      run (target New.code) j qs = some (ops,v) ∧ (u,v) ∈ relation :=
  Change.safe certified h
theorem domain (i : Nat) :
    (rows[i]?.join).isSome = true ↔ ∃ j path,
      Change.arrive Old.code New.code (0,0) path = some (i,j) ∧
      ∀ qs, Change.Agree Old.code New.code (i,j) qs :=
  Change.domain certified i
#print axioms safe
#print axioms domain
`)
	dst := 0
	args := "oldFile,newFile,output"
	if pc >= 0 {
		if rows[pc] < 0 {
			return 0, "", fmt.Errorf("no common arrival with matching future offers at role address %d", pc)
		}
		dst = pairs[rows[pc]].right
		fmt.Fprintf(&b, "theorem selected : rows[%d]?.join.map Prod.fst = some %d := by decide +kernel\n#print axioms selected\n", pc, dst)
		args = "oldFile,newFile"
	}
	fmt.Fprintf(&b, "def main (args : List String) : IO UInt32 := do\n  let [%s] := args | throw <| IO.userError \"expected both roles and any output table\"\n", args)
	r.checkFile(&b, "Old", "oldFile")
	next.checkFile(&b, "New", "newFile")
	if pc < 0 {
		b.WriteString(`  IO.FS.writeFile output ((Lean.toJson (rows.map (·.map Prod.fst))).compress ++ "\n")
`)
	}
	b.WriteString("  return 0\n")
	return dst, b.String(), nil
}
