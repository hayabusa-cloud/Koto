// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	_ "embed"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

//go:embed vote_receipt.lean.txt
var receiptProof string

// receiptArithmetic admits only unsigned arithmetic with total remainders.
// Read each constant at its use site after the Go package has type checked.
func receiptArithmetic(expr ast.Expr, inputs map[string]string, values *goBindings) (string, error) {
	expr = ast.Unparen(expr)
	if n, err := values.unsigned(expr); err == nil {
		return strconv.FormatUint(n, 10), nil
	}
	if !types.Identical(values.TypeOf(expr), types.Typ[types.Uint64]) {
		return "", fmt.Errorf("expected uint64 arithmetic at %s", syntax(expr))
	}
	if input, ok := inputs[syntax(expr)]; ok {
		return input, nil
	}
	op, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return "", fmt.Errorf("unsupported receipt operand %s", syntax(expr))
	}
	left, err := receiptArithmetic(op.X, inputs, values)
	if err != nil {
		return "", err
	}
	if op.Op == token.REM {
		n, err := values.unsigned(op.Y)
		if err != nil || n == 0 {
			return "", fmt.Errorf("receipt remainder requires a positive constant")
		}
		return fmt.Sprintf("(%s %% %d)", left, n), nil
	}
	right, err := receiptArithmetic(op.Y, inputs, values)
	if err != nil {
		return "", err
	}
	switch op.Op {
	case token.ADD:
		return "(plus " + left + " " + right + ")", nil
	case token.SUB:
		return "(minus " + left + " " + right + ")", nil
	}
	return "", fmt.Errorf("unsupported receipt operator %s", op.Op)
}

func (values *goBindings) receiptCast(expr ast.Expr, name string) (ast.Expr, error) {
	cast, ok := ast.Unparen(expr).(*ast.CallExpr)
	if !ok || syntax(cast.Fun) != name || len(cast.Args) != 1 || cast.Ellipsis.IsValid() {
		return nil, fmt.Errorf("expected %s conversion", name)
	}
	// Only the conversion is fixed. Its operand may use named constants.
	return cast.Args[0], values.predeclared(cast.Fun)
}

func (values *goBindings) receiptEndExpr(stmt ast.Stmt) (ast.Expr, error) {
	ret, ok := stmt.(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 2 || syntax(ret.Results[1]) != "true" {
		return nil, fmt.Errorf("expected a successful field end")
	}
	if err := values.predeclared(ret.Results[1]); err != nil {
		return nil, err
	}
	lit, ok := ret.Results[0].(*ast.CompositeLit)
	if !ok || lit.Type == nil || syntax(lit.Type) != "VoteEnd" || len(lit.Elts) != 1 {
		return nil, fmt.Errorf("expected a VoteEnd result")
	}
	field, ok := lit.Elts[0].(*ast.KeyValueExpr)
	if !ok || syntax(field.Key) != "word" {
		return nil, fmt.Errorf("expected the end in VoteEnd.word")
	}
	return values.receiptCast(field.Value, "uint8")
}

func voteReceipt(file *ast.File, values *goBindings) (string, error) {
	end, err := values.method(file, "s VoteStep", "EndAt", "func(offset uint64) (VoteEnd, bool)")
	if err != nil {
		return "", err
	}
	rem, err := values.method(file, "e VoteEnd", "Remaining", "func(offset uint64) int")
	if err != nil {
		return "", err
	}
	cursor, err := values.method(file, "e VoteEnd", "Cursor", "func(offset uint64) (VoteCursor, bool)")
	if err != nil {
		return "", err
	}
	scope := values.pkg.Scope()
	// Reject a pointer-valued Next: field selection could then panic before
	// any arithmetic ran. The receipt and resumed cursor each hold one byte.
	for _, f := range []struct {
		owner, field string
		typ          types.Type
	}{
		{"VoteStep", "Used", types.Typ[types.Int]},
		{"VoteStep", "Next", scope.Lookup("VoteCursor").Type()},
		{"VoteCursor", "missing", types.Typ[types.Uint8]},
		{"VoteEnd", "word", types.Typ[types.Uint8]},
	} {
		typ := scope.Lookup(f.owner).Type()
		st, ok := typ.Underlying().(*types.Struct)
		obj, path, _ := types.LookupFieldOrMethod(typ, false, values.pkg, f.field)
		if !ok || obj == nil || len(path) != 1 || !types.Identical(obj.Type(), f.typ) ||
			(f.owner != "VoteStep" && st.NumFields() != 1) {
			return "", fmt.Errorf("unsupported representation of %s.%s", f.owner, f.field)
		}
	}

	if len(end) != 3 || syntax(end[1]) != "widthLeft := uint64(s.Used) + uint64(s.Next.missing)" {
		return "", fmt.Errorf("expected EndAt to use the credited and remaining byte counts")
	}
	cond, body, err := guarded(end[0])
	if err != nil || syntax(cond) != "s.Used == 0" || len(body) != 1 || syntax(body[0]) != "return VoteEnd{}, false" {
		return "", fmt.Errorf("expected an absent receipt for an empty grant")
	}
	if err := values.predeclared(end[0], end[1]); err != nil {
		return "", err
	}
	expr, err := values.receiptEndExpr(end[2])
	if err != nil {
		return "", err
	}
	encoded, err := receiptArithmetic(expr, map[string]string{"offset": "offset", "widthLeft": "widthLeft"}, values)
	if err != nil {
		return "", err
	}
	if len(rem) != 1 {
		return "", fmt.Errorf("expected one Remaining return")
	}
	ret, ok := rem[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return "", fmt.Errorf("expected a distance result")
	}
	expr, err = values.receiptCast(ret.Results[0], "int")
	if err != nil {
		return "", err
	}
	decoded, err := receiptArithmetic(expr, map[string]string{"offset": "offset", "uint64(e.word)": "word"}, values)
	if err != nil {
		return "", err
	}
	if len(cursor) != 2 || syntax(cursor[0]) != "left := e.Remaining(offset)" ||
		syntax(cursor[1]) != "return VoteCursor{missing: uint8(left)}, left != 0" {
		return "", fmt.Errorf("expected Cursor to resume with the nonzero remaining distance")
	}
	if err := values.predeclared(cursor[1]); err != nil {
		return "", err
	}
	return strings.NewReplacer("END_EXPR", encoded, "REMAINING_EXPR", decoded,
		"INT_BITS", strconv.FormatInt(values.intBits, 10)).Replace(receiptProof), nil
}
