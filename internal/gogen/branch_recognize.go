// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func recognizeCall(stmt ast.Stmt, p lang.Program, binding Binding) (lang.Action, bool, bool) {
	assignment, ok := stmt.(*ast.AssignStmt)
	if !ok || assignment.Tok != token.DEFINE || len(assignment.Rhs) != 1 {
		return lang.Action{}, false, false
	}
	call, ok := assignment.Rhs[0].(*ast.CallExpr)
	if !ok || call.Ellipsis.IsValid() {
		return lang.Action{}, false, false
	}
	selector, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || !ident(selector.X, "host") {
		return lang.Action{}, false, false
	}
	key := ""
	for candidate, method := range binding.Methods {
		if method == selector.Sel.Name {
			key = candidate
		}
	}
	kind, payload, _ := strings.Cut(key, ".")
	a := lang.Action{Kind: kind}
	args := 0
	switch kind {
	case "send":
		a.Value.Type = lang.Unit
		if payload == "bool" {
			args = 1
			if len(call.Args) != 1 || !ident(call.Args[0], "true") && !ident(call.Args[0], "false") {
				return a, false, false
			}
			a.Value = lang.Value{Type: lang.Bool, Bool: ident(call.Args[0], "true")}
		}
	case "recv":
		a.Payload = lang.Unit
		if payload == "bool" {
			a.Payload = lang.Bool
		}
	case "release":
		found := false
		for _, resource := range p.Resources {
			if resource.Name == payload {
				a.Resource, found = resource.ID, true
			}
		}
		if !found {
			return a, false, false
		}
	case "close":
	default:
		return a, false, false
	}
	if len(call.Args) != args {
		return a, false, false
	}
	lhs := []string{"progress", "err"}
	receive := false
	if kind == "recv" && a.Payload == lang.Bool {
		if len(assignment.Lhs) != 3 {
			return a, false, false
		}
		receive = ident(assignment.Lhs[0], "value")
		first := "_"
		if receive {
			first = "value"
		}
		lhs = []string{first, "progress", "err"}
	}
	if len(assignment.Lhs) != len(lhs) {
		return a, false, false
	}
	for i, name := range lhs {
		if !ident(assignment.Lhs[i], name) {
			return a, false, false
		}
	}
	return a, receive, true
}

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

// RecognizeBranch recovers return values, calls and both control edges from
// actual Go syntax. Lean separately checks this graph against the source tree.
func RecognizeBranch(data []byte, p lang.Program, binding Binding) ([]lang.Instruction, error) {
	tree, out, err := lang.Elaborate(p)
	if err != nil {
		return nil, err
	}
	return RecognizeGraph(data, p, binding, out.Type, len(tree.Lower()))
}

func RecognizeGraph(data []byte, p lang.Program, binding Binding, result lang.Type, size int) ([]lang.Instruction, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "target.go", data, 0)
	if err != nil {
		return nil, err
	}
	reject := func() ([]lang.Instruction, error) {
		return nil, fmt.Errorf("target is outside the admitted finite control-graph form")
	}
	if f.Name.Name != binding.Package || len(f.Decls) != 2 {
		return reject()
	}
	header := fmt.Sprintf("package %s; type %s struct { position uint32 }; func (s *%s) Step(host *%s) (progress uint64, ", binding.Package, binding.Machine, binding.Machine, binding.Host)
	if result == lang.Bool {
		header += "result bool, "
	}
	header += "done bool, err error) {}"
	want, err := parser.ParseFile(token.NewFileSet(), "header.go", header, 0)
	if err != nil || !sameSyntax(f.Decls[0], want.Decls[0]) {
		return reject()
	}
	fn, ok := f.Decls[1].(*ast.FuncDecl)
	signature := want.Decls[1].(*ast.FuncDecl)
	if !ok || fn.Name.Name != "Step" || fn.Recv == nil || len(fn.Recv.List) != 1 || !sameSyntax(fn.Type, signature.Type) || fn.Body == nil || len(fn.Body.List) != 2 {
		return reject()
	}
	receiver := fn.Recv.List[0]
	if len(receiver.Names) != 1 || receiver.Names[0].Name != "s" || !sameSyntax(receiver.Type, signature.Recv.List[0].Type) {
		return reject()
	}
	sw, ok := fn.Body.List[0].(*ast.SwitchStmt)
	tag, _ := parser.ParseExpr("s.position")
	if !ok || sw.Init != nil || !sameSyntax(sw.Tag, tag) || len(sw.Body.List) != size || !sameSyntax(fn.Body.List[1], statement(branchReturn(result, "0", lang.Value{}, true))) {
		return reject()
	}
	code := make([]lang.Instruction, len(sw.Body.List))
	for pc, node := range sw.Body.List {
		clause, ok := node.(*ast.CaseClause)
		if !ok || len(clause.List) != 1 || !identCase(clause.List[0], pc) {
			return reject()
		}
		if len(clause.Body) == 1 {
			value := lang.Value{Type: result}
			if result == lang.Bool {
				ret, ok := clause.Body[0].(*ast.ReturnStmt)
				if !ok || len(ret.Results) != 4 || !ident(ret.Results[1], "true") && !ident(ret.Results[1], "false") {
					return reject()
				}
				value.Bool = ident(ret.Results[1], "true")
			}
			if !sameSyntax(clause.Body[0], statement(branchReturn(result, "0", value, true))) {
				return reject()
			}
			code[pc] = lang.Instruction{Kind: "return", Value: value}
			continue
		}
		if len(clause.Body) != 3 && len(clause.Body) != 4 {
			return reject()
		}
		a, receive, ok := recognizeCall(clause.Body[0], p, binding)
		if !ok || !sameSyntax(clause.Body[1], statement(branchPending(result))) {
			return reject()
		}
		instruction := lang.Instruction{Kind: "action", Action: a}
		if receive {
			if len(clause.Body) != 3 {
				return reject()
			}
			choice, ok := clause.Body[2].(*ast.IfStmt)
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
			if len(clause.Body) != 4 {
				return reject()
			}
			next, valid := graphDestination(clause.Body[2], len(code))
			if !valid {
				return reject()
			}
			instruction.Next = next
		}
		code[pc] = instruction
	}
	// Check success observations only after all destinations were recovered.
	for pc, instruction := range code {
		body := sw.Body.List[pc].(*ast.CaseClause).Body
		switch instruction.Kind {
		case "action":
			next := code[instruction.Next]
			if !sameSyntax(body[3], statement(branchReturn(result, "progress", next.Value, next.Kind == "return"))) {
				return reject()
			}
		case "receive":
			choice := body[2].(*ast.IfStmt)
			yes, no := code[instruction.Next], code[instruction.No]
			if !sameSyntax(choice.Body.List[1], statement(branchReturn(result, "progress", yes.Value, yes.Kind == "return"))) || !sameSyntax(choice.Else.(*ast.BlockStmt).List[1], statement(branchReturn(result, "progress", no.Value, no.Kind == "return"))) {
				return reject()
			}
		}
	}
	return code, nil
}

func identCase(expr ast.Expr, pc int) bool {
	literal, ok := expr.(*ast.BasicLit)
	return ok && literal.Kind == token.INT && literal.Value == strconv.Itoa(pc)
}
