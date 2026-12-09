// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"strconv"
	"strings"
)

// Each arg identifier denotes one independent byte literal in the input.
// The two assignments of the default bounds occur at different program points.
const textPattern = `package pattern
type utf8State struct {
	left uint8
	low, high byte
}
func (s *utf8State) feed(p []byte) bool {
	for _, b := range p {
		if s.left != 0 {
			if b < s.low || b > s.high { return false }
			s.left--
			s.low, s.high = argNextLow, argNextHigh
			continue
		}
		s.low, s.high = argLeadLow, argLeadHigh
		switch {
		case b < argASCII:
		case b >= argTwoMin && b <= argTwoMax:
			s.left = argTwoLeft
		case b >= argThreeMin && b <= argThreeMax:
			s.left = argThreeLeft
			if b == argE0 { s.low = argE0Low }
			if b == argED { s.high = argEDHigh }
		case b >= argFourMin && b <= argFourMax:
			s.left = argFourLeft
			if b == argF0 { s.low = argF0Low }
			if b == argF4 { s.high = argF4High }
		default:
			return false
		}
	}
	return true
}`

func goTokens(source string) *scanner.Scanner {
	var scan scanner.Scanner
	file := token.NewFileSet().AddFile("", -1, len(source))
	scan.Init(file, []byte(source), nil, 0)
	return &scan
}

// Compare normalized Go token streams. A changed decision boundary is
// translated and checked by Lean. Unknown control flow has no translation.
func byteLiteralPattern(subject string, pattern, actual *ast.BlockStmt) (*strings.Replacer, error) {
	want, got := goTokens(syntax(pattern)), goTokens(syntax(actual))
	var pairs []string
	for {
		_, tokenWant, expected := want.Scan()
		_, tokenGot, value := got.Scan()
		if tokenWant == token.IDENT && strings.HasPrefix(expected, "arg") {
			n, err := strconv.ParseUint(value, 0, 8)
			if tokenGot != token.INT || err != nil {
				return nil, fmt.Errorf("expected a byte literal for %s", expected)
			}
			pairs = append(pairs, "@"+expected+"@", strconv.FormatUint(n, 10))
			continue
		}
		if tokenWant != tokenGot || expected != value {
			return nil, fmt.Errorf("unsupported %s token near %s %s", subject, tokenGot, value)
		}
		if tokenGot == token.EOF {
			return strings.NewReplacer(pairs...), nil
		}
	}
}

func websocketText(fset *token.FileSet, files []*ast.File, constants *goConstants) (string, error) {
	file := files[0]
	for _, other := range files[1:] {
		if other.Name.Name != file.Name.Name {
			return "", fmt.Errorf("%s declares package %s, expected receiver package %s", fset.Position(other.Package), other.Name.Name, file.Name.Name)
		}
	}
	pattern, err := parser.ParseFile(token.NewFileSet(), "", textPattern, 0)
	if err != nil {
		return "", err
	}
	layout := syntax(pattern.Decls[0].(*ast.GenDecl).Specs[0])
	found := false
	for _, decl := range file.Decls {
		if group, ok := decl.(*ast.GenDecl); ok && group.Tok == token.TYPE {
			for _, spec := range group.Specs {
				found = found || syntax(spec) == layout
			}
		}
	}
	if !found {
		return "", fmt.Errorf("expected the three unsigned byte fields of utf8State")
	}
	body, err := method(file, "s *utf8State", "feed", "func(p []byte) bool")
	if err != nil {
		return "", err
	}
	values, err := byteLiteralPattern("utf8State.feed", pattern.Decls[1].(*ast.FuncDecl).Body, &ast.BlockStmt{List: body})
	if err != nil {
		return "", err
	}
	charge, err := frameAdmission(fset, file, constants)
	if err != nil {
		return "", err
	}
	return values.Replace(textProof) + charge, nil
}

const textProof = `open Koto.Protocol.WebSocket.Text
def extracted (s : Registers) (octet : Byte) : Option Registers :=
  let b := octet.val
  if s.left ≠ 0 then
    if b < s.low ∨ b > s.high then none
    else some ⟨s.left-1, @argNextLow@, @argNextHigh@⟩
  else
    let lo := @argLeadLow@
    let hi := @argLeadHigh@
    if b < @argASCII@ then some ⟨s.left, lo, hi⟩
    else if b ≥ @argTwoMin@ ∧ b ≤ @argTwoMax@ then some ⟨@argTwoLeft@, lo, hi⟩
    else if b ≥ @argThreeMin@ ∧ b ≤ @argThreeMax@ then
      some ⟨@argThreeLeft@, if b = @argE0@ then @argE0Low@ else lo, if b = @argED@ then @argEDHigh@ else hi⟩
    else if b ≥ @argFourMin@ ∧ b ≤ @argFourMax@ then
      some ⟨@argFourLeft@, if b = @argF0@ then @argF0Low@ else lo, if b = @argF4@ then @argF4High@ else hi⟩
    else none

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem byte_refines : Refines extracted := by
  have normal (s : Registers) (b : Byte) : extracted s b = extracted s.normalize b := by
    obtain ⟨n, lo, hi⟩ := s
    cases n <;> rfl
  have table (q : State) : ∀ b : Byte, (extracted q.registers b).map Registers.normalize =
      (step q b).map State.registers := by cases q <;> decide
  intro q s b atCut
  rw [normal s b, atCut]
  exact table q b

theorem source_refines (q : State) (s : Registers) (atCut : s.normalize = q.registers)
    (w : List Byte) : (∃ t, Feed extracted s w = some t ∧ t.left = 0) ↔ Suffix q.slots w :=
  feed_completes byte_refines q s atCut w

theorem scan_cost (q : State) (s : Registers) (atCut : s.normalize = q.registers) (w : List Byte) :
    inspections extracted s w = inspections step q w := inspection_cost byte_refines q s atCut w

def accepts (s : Registers) (room : Nat) (w : List Byte) : Prop :=
  w.length ≤ room ∧ ∃ t, Feed extracted s w = some t ∧ t.left = 0

theorem recovery (q t : State) (a b : Registers) (r s : Nat)
    (ha : a.normalize = q.registers) (hb : b.normalize = t.registers) :
    (∀ w, accepts a r w ↔ accepts b s w) ↔ family.key q r = family.key t s := by
  simpa only [accepts, source_refines q a ha, source_refines t b hb, Completes]
    using completion_iff q t r s
#koto_audit byte_refines
#koto_audit source_refines
#koto_audit scan_cost
#koto_audit recovery
`
