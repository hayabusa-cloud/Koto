// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	_ "embed"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

//go:embed vote_reader.lean.txt
var voteReaderProof string

// The matched body fixes evaluation order, both span boundaries and the
// zero values of omitted result fields. The byte operands come from the input.
const voteReaderPattern = `package pattern
func (c VoteCursor) Step(first, second []byte) VoteStep {
	if len(first) == 0 { first, second = second, nil }
	if len(first) == 0 { return VoteStep{Next: c} }
	need := int(c.missing)
	if need == 0 {
		head := first[argHeadIndex]
		need = 1 << (head >> argWidthShift)
		if need == 1 {
			return VoteStep{Used: 1, Ready: true, Yes: head&argHeadMask != 0}
		}
	}
	if need <= len(first) {
		return VoteStep{Used: need, Ready: true, Yes: first[need-argFirstBack]&argFirstMask != 0}
	}
	inSecond := need - len(first)
	if inSecond <= len(second) {
		return VoteStep{Used: need, Ready: true, Yes: second[inSecond-argSecondBack]&argSecondMask != 0}
	}
	return VoteStep{Next: VoteCursor{missing: uint8(inSecond - len(second))}, Used: len(first) + len(second)}
}`

func voteReader(file *ast.File, values *goBindings) (string, error) {
	body, err := values.method(file, "c VoteCursor", "Step", "func(first, second []byte) VoteStep")
	if err != nil {
		return "", err
	}
	scope := values.pkg.Scope()
	for _, name := range []string{"len", "nil", "byte"} {
		if scope.Lookup(name) != nil {
			return "", fmt.Errorf("expected predeclared %s in VoteCursor.Step", name)
		}
	}
	// The receipt profile already checked the two count fields and the cursor.
	// Step also returns exactly two flags of the predeclared Boolean type.
	step := scope.Lookup("VoteStep").Type()
	if step.Underlying().(*types.Struct).NumFields() != 4 {
		return "", fmt.Errorf("expected the four ballot result fields")
	}
	for _, name := range []string{"Ready", "Yes"} {
		obj, path, _ := types.LookupFieldOrMethod(step, false, values.pkg, name)
		if obj == nil || len(path) != 1 || !types.Identical(obj.Type(), types.Typ[types.Bool]) {
			return "", fmt.Errorf("expected Boolean VoteStep.%s", name)
		}
	}
	pattern, err := parser.ParseFile(token.NewFileSet(), "step.go", voteReaderPattern, 0)
	if err != nil {
		return "", err
	}
	operands, err := byteLiteralPattern("VoteCursor.Step", pattern.Decls[0].(*ast.FuncDecl).Body, &ast.BlockStmt{List: body})
	if err != nil {
		return "", err
	}
	return strings.ReplaceAll(operands.Replace(voteReaderProof), "INT_BITS", strconv.FormatInt(values.intBits, 10)), nil
}
