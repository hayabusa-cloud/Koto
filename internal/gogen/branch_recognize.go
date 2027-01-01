// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"strconv"

	"code.hybscloud.com/koto/internal/lang"
)

func graphDestination(stmt ast.Stmt, length int) (int, bool) {
	a, ok := stmt.(*ast.AssignStmt)
	if !ok || a.Tok != token.ASSIGN || len(a.Lhs) != 1 || len(a.Rhs) != 1 {
		return 0, false
	}
	literal, ok := a.Rhs[0].(*ast.BasicLit)
	if !ok || literal.Kind != token.INT {
		return 0, false
	}
	n, err := strconv.Atoi(literal.Value)
	return n, err == nil && n >= 0 && n < length && sameSyntax(stmt, statement(fmt.Sprintf("s.position = %d", n)))
}

// RecognizeGraph recovers return values, calls and both control edges from
// actual Go syntax. Lean separately checks this graph against the source tree.
func RecognizeGraph(data []byte, p lang.Program, binding Binding, result lang.Type, size int) ([]lang.Instruction, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "target.go", data, 0)
	if err != nil {
		return nil, err
	}
	reject := func() ([]lang.Instruction, error) {
		return nil, fmt.Errorf("target is outside the admitted finite control-graph form")
	}
	cases, ok := stepCases(f, binding, lang.Value{Type: result}, size)
	if !ok {
		return reject()
	}
	methods := binding.methodKeys()
	code := make([]lang.Instruction, size)
	for pc, body := range cases {
		if len(body) == 1 {
			value := lang.Value{Type: result}
			if result == lang.Bool {
				ret, ok := body[0].(*ast.ReturnStmt)
				if !ok || len(ret.Results) != 4 || !ident(ret.Results[1], "true") && !ident(ret.Results[1], "false") {
					return reject()
				}
				value.Bool = ident(ret.Results[1], "true")
			}
			if !matchesReturn(body[0], result, "0", value, true) {
				return reject()
			}
			code[pc] = lang.Instruction{Kind: "return", Value: value}
			continue
		}
		if len(body) != 3 && len(body) != 4 {
			return reject()
		}
		a, receive, ok := recognizeCall(body[0], p, methods)
		if !ok || !matchesPending(body[1], result) {
			return reject()
		}
		instruction := lang.Instruction{Kind: "action", Action: a}
		if receive {
			if len(body) != 3 {
				return reject()
			}
			choice, ok := body[2].(*ast.IfStmt)
			if !ok || choice.Init != nil || !ident(choice.Cond, "value") || len(choice.Body.List) != 2 {
				return reject()
			}
			other, ok := choice.Else.(*ast.BlockStmt)
			if !ok || len(other.List) != 2 {
				return reject()
			}
			yes, validYes := graphDestination(choice.Body.List[0], len(code))
			no, validNo := graphDestination(other.List[0], len(code))
			if !validYes || !validNo {
				return reject()
			}
			instruction.Kind, instruction.Next, instruction.No = "receive", yes, no
		} else {
			if len(body) != 4 {
				return reject()
			}
			next, valid := graphDestination(body[2], len(code))
			if !valid {
				return reject()
			}
			instruction.Next = next
		}
		code[pc] = instruction
	}
	// Check success observations only after all destinations were recovered.
	for pc, instruction := range code {
		body := cases[pc]
		switch instruction.Kind {
		case "action":
			next := code[instruction.Next]
			if !matchesReturn(body[3], result, "progress", next.Value, next.Kind == "return") {
				return reject()
			}
		case "receive":
			choice := body[2].(*ast.IfStmt)
			yes, no := code[instruction.Next], code[instruction.No]
			if !matchesReturn(choice.Body.List[1], result, "progress", yes.Value, yes.Kind == "return") || !matchesReturn(choice.Else.(*ast.BlockStmt).List[1], result, "progress", no.Value, no.Kind == "return") {
				return reject()
			}
		}
	}
	return code, nil
}
