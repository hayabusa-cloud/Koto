// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

// Each tag is local to one old PC. Search order gives the entry pair tag
// zero and a shortest witness for every pair. Only Lean renders host data.
func writeHistory(b *strings.Builder, size int, pairs []arrival) {
	rows := make([][]int, size)
	tags := make([]int, len(pairs))
	for j, p := range pairs {
		tags[j] = len(rows[p.left])
		rows[p.left] = append(rows[p.left], j)
	}
	b.WriteByte('[')
	for i, row := range rows {
		if i != 0 {
			b.WriteString(",\n")
		}
		b.WriteString("  [")
		for k, j := range row {
			if k != 0 {
				b.WriteString(", ")
			}
			p := pairs[j]
			fmt.Fprintf(b, "⟨%d, %d, %d, ", p.right, tags[p.no], tags[p.yes])
			writeArrival(b, pairs, j)
			b.WriteString("⟩")
		}
		b.WriteByte(']')
	}
	b.WriteString("]\n")
}

// History tracks the replacement's exact address even when the old image
// shares a suffix that the replacement stores at several addresses.
func (before Endpoint) History(after Endpoint) (string, error) {
	layouts, err := relocationLayouts(before, after)
	if err != nil {
		return "", err
	}
	old, next := layouts[0], layouts[1]
	pairs, bad, err := commonArrivals(old.code, next.code)
	if err != nil {
		return "", err
	}
	if len(bad) != 0 {
		return "", fmt.Errorf("history diverges %s", old.Program.divergence(old.code, next.code, pairs, 0))
	}
	var b strings.Builder
	writeReplacementHeader(&b, layouts...)
	writePairLaws(&b, "Old", "New", old, next)
	b.WriteString("def rows : Role.History.Table := ")
	writeHistory(&b, len(old.code), pairs)
	b.WriteString(`theorem certified : Role.History.check Old.target New.target rows = true := by decide +kernel
theorem entry : LiveRevision.Same ⟨Old.target,0⟩ ⟨New.target,0⟩ :=
  ⟨_,_,matchCode_sound Old.represented,matchCode_sound New.represented,by first | rfl | decide +kernel⟩
theorem preserves_source : EndpointHistory.Correct Old.source Old.initial Old.expected Old.target New.target rows :=
  EndpointHistory.source certified entry Old.source_accepted Old.specialized Old.represented
theorem necessary : EndpointHistory.LowerBound Old.initial Old.target New.target rows :=
  EndpointHistory.necessary certified entry Old.accepted (matchCode_sound Old.represented)
#koto_audit New.source_accepted
#koto_audit New.specialized
#koto_audit same_interface
#koto_audit old_covers
#koto_audit new_covers
#koto_audit certified
#koto_audit entry
#koto_audit preserves_source
#koto_audit necessary
`)
	writeReplacementTable(&b, layouts, "(Role.History.render rows)")
	return b.String(), nil
}

// RoleHistory derives the extra state needed for a recurring role.
func (r *Role) RoleHistory(next *Role) (string, error) {
	pairs, bad, err := r.arrivals(next)
	if err != nil {
		return "", err
	}
	if len(bad) != 0 {
		return "", fmt.Errorf("history diverges %s", r.Program.divergence(r.Code, next.Code, pairs, 0))
	}
	var b strings.Builder
	b.WriteString("import Proof.Artifact\nimport Proof.RoleHistory\n" + roleHeader)
	r.writeFacts(&b, "Old", r.Code)
	next.writeFacts(&b, "New", next.Code)
	b.WriteString("def rows : History.Table := ")
	writeHistory(&b, len(r.Code), pairs)
	b.WriteString(`theorem certified : History.check Old.code New.code rows = true := by decide +kernel
theorem cut (qs : List Poll) :
    ∃ ops d k x y, run (History.step Old.code rows) (0,0) qs = some (ops,d) ∧
      History.resume rows d = some k ∧
      run (source Old.spec) (.again Old.spec.start) qs = some (ops,x) ∧
      fits Old.code Old.entries d.1 x = true ∧
      run (source New.spec) (.again New.spec.start) qs = some (ops,y) ∧
      fits New.code New.entries k y = true :=
  History.source_cut certified Old.checked New.checked qs
#print axioms certified
#print axioms cut
#print axioms History.necessary
def main (args : List String) : IO UInt32 := do
  let [oldFile,newFile,output] := args | throw <| IO.userError "expected both roles and output table"
`)
	r.checkFile(&b, "Old", "oldFile")
	next.checkFile(&b, "New", "newFile")
	b.WriteString("  Koto.Artifact.writeText output (History.render rows)\n  return 0\n")
	return b.String(), nil
}
