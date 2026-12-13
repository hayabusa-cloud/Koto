// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

// RoleHistory derives the extra state needed to recover the replacement's
// exact address after every poll prefix. The tag is local to the old PC.
// Search order gives the initial pair tag zero and a shortest witness for
// every other pair. Only Lean writes the table used by the host.
func (r *Role) RoleHistory(next *Role) (string, error) {
	pairs, bad, err := r.arrivals(next)
	if err != nil {
		return "", err
	}
	if len(bad) > 0 {
		// Direct mismatches precede their predecessors in the search.
		p := pairs[bad[0]]
		var path strings.Builder
		writeArrival(&path, pairs, bad[0])
		return "", fmt.Errorf("history diverges after committed replies %s: offers differ at addresses %d and %d", path.String(), p.left, p.right)
	}
	rows := make([][]int, len(r.Code))
	tags := make([]int, len(pairs))
	for j, p := range pairs {
		tags[j] = len(rows[p.left])
		rows[p.left] = append(rows[p.left], j)
	}

	var b strings.Builder
	b.WriteString("import Proof.RoleHistory\n" + roleHeader)
	r.writeFacts(&b, "Old", r.Code)
	next.writeFacts(&b, "New", next.Code)
	b.WriteString("def rows : History.Table := [")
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
			fmt.Fprintf(&b, "⟨%d, %d, %d, ", p.right, tags[p.no], tags[p.yes])
			writeArrival(&b, pairs, j)
			b.WriteString("⟩")
		}
		b.WriteByte(']')
	}
	b.WriteString(`]
theorem certified : History.check Old.code New.code rows = true := by decide +kernel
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
	b.WriteString("  IO.FS.writeFile output (History.render rows)\n  return 0\n")
	return b.String(), nil
}
