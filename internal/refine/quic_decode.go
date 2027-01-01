// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"fmt"
	"go/ast"
	"go/token"
	"strconv"
	"strings"
)

func varintDecode(file *ast.File, constants *goBindings, scope string) (string, error) {
	standardBinary := false
	for _, imp := range file.Imports {
		if imp.Path.Value == `"encoding/binary"` && (imp.Name == nil || imp.Name.Name == "binary") {
			standardBinary = true
		}
	}
	if file.Name.Name != "zqic" || !standardBinary {
		return "", fmt.Errorf("expected package zqic with the standard encoding/binary import")
	}
	body, err := constants.routine(file, "ConsumeVarint", "func(b []byte) (uint64, int)")
	if err != nil {
		return "", err
	}
	if err := constants.predeclared(body); err != nil {
		return "", err
	}
	s := body.List
	if len(s) != 6 || syntax(s[1]) != "prefix := b[0] >> 6" || syntax(s[2]) != "length := 1 << prefix" ||
		syntax(s[5]) != "return 0, 0" {
		return "", fmt.Errorf("expected ConsumeVarint to derive the width from the first byte")
	}
	for _, guard := range []struct {
		stmt ast.Stmt
		cond string
	}{{s[0], "len(b) == 0"}, {s[3], "len(b) < length"}} {
		cond, block, err := guarded(guard.stmt)
		if err != nil || syntax(cond) != guard.cond || len(block) != 1 || syntax(block[0]) != "return 0, 0" {
			return "", fmt.Errorf("expected ConsumeVarint to return (0, 0) when %s", guard.cond)
		}
	}
	widths, ok := s[4].(*ast.SwitchStmt)
	if !ok || widths.Init != nil || widths.Tag == nil || syntax(widths.Tag) != "length" || len(widths.Body.List) != 4 {
		return "", fmt.Errorf("expected a switch on the four wire widths")
	}
	words := map[string]string{
		"1": "b[0]", "2": "binary.BigEndian.Uint16(b[:2])",
		"4": "binary.BigEndian.Uint32(b[:4])", "8": "binary.BigEndian.Uint64(b[:8])",
	}
	var arms strings.Builder
	for _, stmt := range widths.Body.List {
		branch := stmt.(*ast.CaseClause)
		if len(branch.List) != 1 || len(branch.Body) != 1 {
			return "", fmt.Errorf("expected one field read per wire width")
		}
		width := syntax(branch.List[0])
		word, ok := words[width]
		if !ok {
			return "", fmt.Errorf("unexpected or repeated wire width %s", width)
		}
		delete(words, width)
		ret, ok := branch.Body[0].(*ast.ReturnStmt)
		if !ok || len(ret.Results) != 2 {
			return "", fmt.Errorf("expected a value and consumed count at width %s", width)
		}
		value := ret.Results[0]
		if width != "8" {
			cast, ok := value.(*ast.CallExpr)
			if !ok || syntax(cast.Fun) != "uint64" || len(cast.Args) != 1 || cast.Ellipsis.IsValid() {
				return "", fmt.Errorf("expected unsigned widening at width %s", width)
			}
			value = cast.Args[0]
		}
		masked, ok := value.(*ast.BinaryExpr)
		if !ok || masked.Op != token.AND || syntax(masked.X) != word {
			return "", fmt.Errorf("expected a masked network-order read at width %s", width)
		}
		mask, err := strconv.ParseUint(syntax(masked.Y), 0, 64)
		if err != nil {
			return "", fmt.Errorf("invalid mask at width %s: %w", width, err)
		}
		count, err := strconv.ParseUint(syntax(ret.Results[1]), 0, 64)
		if err != nil {
			return "", fmt.Errorf("invalid consumed count at width %s: %w", width, err)
		}
		read := "bigEndian ((head :: tail).take " + width + ")"
		if width == "1" {
			read = "head.toNat"
		}
		fmt.Fprintf(&arms, "      | %s => (%s &&& %d, %d)\n", width, read, mask, count)
	}
	return "namespace Koto.Protocol.QUIC." + scope + `
def extracted : List UInt8 → Nat × Nat
  | [] => (0, 0)
  | head :: tail =>
    let n := 1 <<< (head.toNat >>> 6)
    if (head :: tail).length < n then (0, 0) else
      match n with
` + arms.String() + `      | _ => (0, 0)
theorem source_refines (input : List UInt8) : extracted input = consume input := by
  cases input with
  | nil => rfl
  | cons head tail =>
    simp only [extracted, consume, wireBytes_shift]
    split
    · rfl
    · rcases wireBytes_cases head with h | h | h | h <;> rw [h]
      · have first : bigEndian ((head :: tail).take 1) = head.toNat := by simp [bigEndian]
        rw [first]
        exact congrArg (fun v => (v, 1)) (Nat.and_two_pow_sub_one_eq_mod head.toNat 6)
      · exact congrArg (fun v => (v, 2)) (Nat.and_two_pow_sub_one_eq_mod (bigEndian ((head :: tail).take 2)) 14)
      · exact congrArg (fun v => (v, 4)) (Nat.and_two_pow_sub_one_eq_mod (bigEndian ((head :: tail).take 4)) 30)
      · exact congrArg (fun v => (v, 8)) (Nat.and_two_pow_sub_one_eq_mod (bigEndian ((head :: tail).take 8)) 62)
#koto_audit source_refines
end Koto.Protocol.QUIC.` + scope + "\n", nil
}

// varintBytes checks the callee from the same Go input as the borrowing operation.
func varintBytes(file *ast.File, constants *goBindings) (string, error) {
	prefix, err := varintDecode(file, constants, "ConsumeVarintBytes.Prefix")
	if err != nil {
		return "", err
	}
	body, err := constants.routine(file, "consumeVarintBytes", "func(b []byte) ([]byte, int)")
	if err != nil {
		return "", err
	}
	if err := constants.predeclared(body); err != nil {
		return "", err
	}
	s := body.List
	if len(s) != 4 || syntax(s[0]) != "length, n := ConsumeVarint(b)" || syntax(s[2]) != "end := n + int(length)" {
		return "", fmt.Errorf("expected the decoded length and width to determine the end of the byte field")
	}
	cond, block, err := guarded(s[1])
	if err != nil || len(block) != 1 || syntax(block[0]) != "return nil, 0" {
		return "", fmt.Errorf("expected a nil slice and zero consumption on incomplete input")
	}
	tooShort := map[string]string{
		"n == 0 || length > uint64(len(b)-n)":  ">",
		"n == 0 || length >= uint64(len(b)-n)": "≥",
	}[syntax(cond)]
	if tooShort == "" {
		return "", fmt.Errorf("expected a length check against the remaining input before conversion to int")
	}
	ret, ok := s[3].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 2 {
		return "", fmt.Errorf("expected a payload slice and consumed byte count")
	}
	view, ok := ret.Results[0].(*ast.SliceExpr)
	if !ok || syntax(view.X) != "b" || view.Low == nil || syntax(view.Low) != "n" || view.High == nil || syntax(view.High) != "end" {
		return "", fmt.Errorf("expected the borrowed input interval b[n:end]")
	}
	limit := "_capacity"
	if view.Slice3 {
		if view.Max == nil || syntax(view.Max) != "end" {
			return "", fmt.Errorf("unsupported payload slice capacity")
		}
		limit = "stop"
	}
	count := map[string]string{"n": "width", "end": "stop"}[syntax(ret.Results[1])]
	if count == "" {
		return "", fmt.Errorf("expected a byte offset as the consumed count")
	}
	return prefix + fmt.Sprintf(`namespace Koto.Protocol.QUIC.ConsumeVarintBytes
def extracted (input : List UInt8) (_capacity : Nat) : Option ByteBorrow × Nat :=
  let (size, width) := Prefix.extracted input
  if width = 0 ∨ size %s input.length - width then (none, 0) else
    let stop := width + size
    (some ⟨width, stop - width, %s - width⟩, %s)

theorem source_refines (input : List UInt8) (capacity : Nat) (_valid : input.length ≤ capacity) :
    extracted input capacity = borrowBytes input := by
  have bound := consume_span_le input
  simp only [extracted, Prefix.source_refines, borrowBytes]
  generalize h : consume input = p at *
  obtain ⟨size, width⟩ := p
  dsimp only at *
  by_cases fits : 0 < width ∧ width + size ≤ input.length
  · have present : ¬ (width = 0 ∨ size > input.length - width) := by omega
    simp [fits, present]
  · have absent : width = 0 ∨ size > input.length - width := by omega
    simp [fits, absent]

theorem int_bounds (input : List UInt8) (intMax : Nat) (fit : input.length ≤ intMax)
    (available : (Prefix.extracted input).1 ≤ input.length - (Prefix.extracted input).2) :
    (Prefix.extracted input).1 ≤ intMax ∧ (Prefix.extracted input).2 + (Prefix.extracted input).1 ≤ intMax := by
  simp only [Prefix.source_refines] at available ⊢
  exact borrowBytes_int_bounds input intMax fit available
#koto_audit source_refines
#koto_audit int_bounds
end Koto.Protocol.QUIC.ConsumeVarintBytes
`, tooShort, limit, count), nil
}
