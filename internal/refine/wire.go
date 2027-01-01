// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"fmt"
	"go/ast"
	"go/token"
	"math"
)

func masking(file *ast.File, constants *goBindings) (string, error) {
	body, err := constants.routine(file, "MaskPayload", "func(data []byte, key [4]byte)")
	if err != nil {
		return "", err
	}
	if len(body.List) != 1 {
		return "", fmt.Errorf("expected a single payload loop")
	}
	if syntax(body.List[0]) == "maskBytes(data, data, key, 0)" {
		return wordMask(file, constants)
	}
	loop, ok := body.List[0].(*ast.RangeStmt)
	if !ok || loop.Tok != token.DEFINE || loop.Key == nil || syntax(loop.Key) != "i" || loop.Value != nil || syntax(loop.X) != "data" || len(loop.Body.List) != 1 {
		return "", fmt.Errorf("expected a loop over the payload indices")
	}
	assign, ok := loop.Body.List[0].(*ast.AssignStmt)
	if !ok || assign.Tok != token.XOR_ASSIGN || len(assign.Lhs) != 1 || len(assign.Rhs) != 1 || syntax(assign.Lhs[0]) != "data[i]" {
		return "", fmt.Errorf("expected an in-place XOR of the current byte")
	}
	key, ok := assign.Rhs[0].(*ast.IndexExpr)
	if !ok || syntax(key.X) != "key" {
		return "", fmt.Errorf("expected an indexed masking key")
	}
	index, ok := key.Index.(*ast.BinaryExpr)
	if !ok || index.Op != token.AND || syntax(index.X) != "i" {
		return "", fmt.Errorf("expected the index modulo a power of two")
	}
	mask, err := constants.unsigned(index.Y)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf(`open Koto.Protocol.WebSocket
def slot (i : Nat) := i &&& %d
theorem source_index (i : Nat) : slot i = i %% 4 := key_index i
def extracted (k : Key) (i : Nat) : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | b :: bs => (b ^^^ k ⟨slot i, by rw [source_index]; omega⟩) :: extracted k (i+1) bs
theorem source_refines (k : Key) (p : List (BitVec 8)) (i : Nat) :
    extracted k i p = mask k i p := by
  induction p generalizing i with
  | nil => rfl
  | cons b bs ih => simp [extracted, mask_cons, source_index, ih]
#koto_audit source_refines
`, mask), nil
}

func (values *goBindings) method(file *ast.File, receiver, name, signature string) ([]ast.Stmt, error) {
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != name || fn.Recv == nil || len(fn.Recv.List) != 1 {
			continue
		}
		recv := fn.Recv.List[0]
		if len(recv.Names) == 1 && recv.Names[0].Name+" "+syntax(recv.Type) == receiver &&
			syntax(fn.Type) == signature && fn.Body != nil {
			return fn.Body.List, values.predeclared(fn.Type)
		}
	}
	return nil, fmt.Errorf("unsupported (%s).%s signature or body", receiver, name)
}

func guarded(s ast.Stmt) (ast.Expr, []ast.Stmt, error) {
	test, ok := s.(*ast.IfStmt)
	if !ok || test.Init != nil || test.Else != nil {
		return nil, nil, fmt.Errorf("expected a single error guard")
	}
	return test.Cond, test.Body.List, nil
}

func windowStatus(body []ast.Stmt) (string, error) {
	label, err := returned(body)
	if err == nil {
		switch label {
		case "nil":
			return ".ok", nil
		case "ErrFlowControlError":
			return ".invalid", nil
		case "ErrFlowControlExhaust":
			return ".exhausted", nil
		case "ErrFlowControlOverflow":
			return ".overflow", nil
		}
	}
	return "", fmt.Errorf("expected a window status return")
}

func guardResult(s ast.Stmt, condition string) (string, error) {
	test, branch, err := guarded(s)
	if err != nil || syntax(test) != condition {
		return "", fmt.Errorf("expected guard %s", condition)
	}
	return windowStatus(branch)
}

func windows(file *ast.File, constants *goBindings) (string, error) {
	hasSize := false
	for _, decl := range file.Decls {
		group, ok := decl.(*ast.GenDecl)
		if !ok || group.Tok != token.TYPE {
			continue
		}
		for _, s := range group.Specs {
			typ := s.(*ast.TypeSpec)
			st, ok := typ.Type.(*ast.StructType)
			if typ.Name.Name == "FlowWindow" && ok && len(st.Fields.List) == 1 {
				field := st.Fields.List[0]
				hasSize = len(field.Names) == 1 && field.Names[0].Name == "size" && syntax(field.Type) == "int32"
			}
		}
	}
	if !hasSize {
		return "", fmt.Errorf("expected FlowWindow with a signed int32 size")
	}
	debit, err := constants.method(file, "w *FlowWindow", "Consume", "func(n int32) error")
	if err != nil {
		return "", err
	}
	credit, err := constants.method(file, "w *FlowWindow", "Update", "func(increment int32) error")
	if err != nil {
		return "", err
	}
	if len(debit) != 4 || len(credit) != 5 || syntax(debit[2]) != "w.size -= n" || syntax(credit[1]) != "newSize := int64(w.size) + int64(increment)" || syntax(credit[3]) != "w.size = int32(newSize)" {
		return "", fmt.Errorf("unsupported window assignment or integer conversion")
	}
	if err := constants.predeclared(debit[3], credit[1], credit[3], credit[4]); err != nil {
		return "", err
	}
	di, err := guardResult(debit[0], "n < 0")
	if err != nil {
		return "", err
	}
	debitTest, exhausted, err := guarded(debit[1])
	if err != nil {
		return "", err
	}
	var debitGuard string
	switch syntax(debitTest) {
	case "w.size < n && n != 0":
		debitGuard = "w < n ∧ n ≠ 0"
	case "w.size < n":
		debitGuard = "w < n"
	default:
		return "", fmt.Errorf("unsupported window debit guard %s", syntax(debitTest))
	}
	de, err := windowStatus(exhausted)
	if err != nil {
		return "", err
	}
	dok, err := windowStatus(debit[3:])
	if err != nil {
		return "", err
	}
	ci, err := guardResult(credit[0], "increment <= 0")
	if err != nil {
		return "", err
	}
	test, branch, err := guarded(credit[2])
	if err != nil {
		return "", err
	}
	cmp, ok := test.(*ast.BinaryExpr)
	if !ok || cmp.Op != token.GTR || syntax(cmp.X) != "newSize" {
		return "", fmt.Errorf("expected signed maximum-window comparison")
	}
	bound, err := constants.unsigned(cmp.Y)
	if err != nil {
		return "", fmt.Errorf("signed window limit: %w", err)
	}
	if bound > math.MaxInt64 {
		return "", fmt.Errorf("invalid signed window limit")
	}
	co, err := windowStatus(branch)
	if err != nil {
		return "", err
	}
	cok, err := windowStatus(credit[4:])
	if err != nil {
		return "", err
	}
	return fmt.Sprintf(`open Koto.Protocol.HTTP2
def debit (w n : Int32) : Status × Int32 :=
  if n < 0 then (%s,w) else if %s then (%s,w) else (%s,w-n)
def credit (w n : Int32) : Status × Int32 :=
  if n ≤ 0 then (%s,w) else
    let sum := w.toInt64 + n.toInt64
    if sum > %d then (%s,w) else (%s,sum.toInt32)
theorem debit_refines (w n : Int32) : Debit w.toInt n.toInt (debit w n).1 (debit w n).2.toInt :=
  consume_refines w n
theorem debit_exact (w n : Int32) (s : Status) (remaining : Int) :
    Debit w.toInt n.toInt s remaining ↔ (debit w n).1 = s ∧ (debit w n).2.toInt = remaining :=
  consume_exact w n s remaining
theorem credit_refines (w n : Int32) : Credit w.toInt n.toInt (credit w n).1 (credit w n).2.toInt :=
  update_refines w n
#koto_audit debit_refines
#koto_audit debit_exact
#koto_audit credit_refines
`, di, debitGuard, de, dok, ci, bound, co, cok), nil
}
