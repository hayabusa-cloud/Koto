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

func ident(e ast.Expr, name string) bool { id, ok := e.(*ast.Ident); return ok && id.Name == name }
func statement(text string) ast.Stmt {
	f, err := parser.ParseFile(token.NewFileSet(), "pattern.go", "package pattern\nfunc f(){"+text+"}", 0)
	if err != nil {
		panic(err)
	}
	return f.Decls[0].(*ast.FuncDecl).Body.List[0]
}

// Recognize checks the entire emitted control skeleton and recovers actions
// from actual call sites, independently of their expected source order.
func Recognize(code []byte, p lang.Program, binding Binding) ([]lang.Action, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "target.go", code, 0)
	if err != nil {
		return nil, err
	}
	reject := func() ([]lang.Action, error) {
		return nil, fmt.Errorf("target is outside the admitted direct-state-machine form")
	}
	if f.Name.Name != binding.Package || len(f.Decls) != 2 {
		return reject()
	}
	wantType, err := parser.ParseFile(token.NewFileSet(), "type.go", fmt.Sprintf("package %s; type %s struct { position uint32 }", binding.Package, binding.Machine), 0)
	if err != nil || !sameSyntax(f.Decls[0], wantType.Decls[0]) {
		return reject()
	}
	fn, ok := f.Decls[1].(*ast.FuncDecl)
	if !ok || fn.Name.Name != "Step" || fn.Body == nil || len(fn.Body.List) != 2 {
		return reject()
	}
	result := "progress uint64, done bool, err error"
	if p.Result.Type == lang.Bool {
		result = "progress uint64, result bool, done bool, err error"
	}
	wantFn, _ := parser.ParseFile(token.NewFileSet(), "signature.go", fmt.Sprintf("package %s; func (s *%s) Step(host *%s) (%s) {}", binding.Package, binding.Machine, binding.Host, result), 0)
	signature := wantFn.Decls[0].(*ast.FuncDecl)
	if !sameSyntax(fn.Type, signature.Type) || fn.Recv == nil || len(fn.Recv.List) != 1 {
		return reject()
	}
	receiver := fn.Recv.List[0]
	if len(receiver.Names) != 1 || receiver.Names[0].Name != "s" || !sameSyntax(receiver.Type, signature.Recv.List[0].Type) {
		return reject()
	}
	sw, ok := fn.Body.List[0].(*ast.SwitchStmt)
	if !ok || sw.Init != nil || len(sw.Body.List) != len(p.Actions) {
		return reject()
	}
	tag, err := parser.ParseExpr("s.position")
	if err != nil || !sameSyntax(sw.Tag, tag) {
		return reject()
	}
	terminal := "return 0, true, nil"
	if p.Result.Type == lang.Bool {
		terminal = fmt.Sprintf("return 0, %t, true, nil", p.Result.Bool)
	}
	if !sameSyntax(fn.Body.List[1], statement(terminal)) {
		return reject()
	}
	inverse := make(map[string]string)
	for key, method := range binding.Methods {
		inverse[method] = key
	}
	var actions []lang.Action
	for i, node := range sw.Body.List {
		clause, ok := node.(*ast.CaseClause)
		if !ok || len(clause.List) != 1 || len(clause.Body) != 4 {
			return reject()
		}
		literal, ok := clause.List[0].(*ast.BasicLit)
		if !ok || literal.Kind != token.INT || literal.Value != strconv.Itoa(i) {
			return reject()
		}
		callStatement, ok := clause.Body[0].(*ast.AssignStmt)
		if !ok || callStatement.Tok != token.DEFINE || len(callStatement.Rhs) != 1 {
			return reject()
		}
		call, ok := callStatement.Rhs[0].(*ast.CallExpr)
		if !ok || call.Ellipsis.IsValid() {
			return reject()
		}
		selector, ok := call.Fun.(*ast.SelectorExpr)
		if !ok || !ident(selector.X, "host") {
			return reject()
		}
		key, exists := inverse[selector.Sel.Name]
		if !exists {
			return reject()
		}
		kind, payload, _ := strings.Cut(key, ".")
		action := lang.Action{Kind: kind}
		switch kind {
		case "send":
			action.Value.Type = lang.Unit
			if payload == "bool" {
				if len(call.Args) != 1 || (!ident(call.Args[0], "true") && !ident(call.Args[0], "false")) {
					return reject()
				}
				action.Value = lang.Value{Type: lang.Bool, Bool: ident(call.Args[0], "true")}
			} else if len(call.Args) != 0 {
				return reject()
			}
		case "recv":
			if len(call.Args) != 0 {
				return reject()
			}
			action.Payload = lang.Unit
			if payload == "bool" {
				action.Payload = lang.Bool
			}
		case "release":
			if len(call.Args) != 0 {
				return reject()
			}
			found := false
			for _, resource := range p.Resources {
				if resource.Name == payload {
					action.Resource = resource.ID
					found = true
				}
			}
			if !found {
				return reject()
			}
		case "close":
			if len(call.Args) != 0 {
				return reject()
			}
		default:
			return reject()
		}
		lhs := []string{"progress", "err"}
		if kind == "recv" && action.Payload == lang.Bool {
			lhs = []string{"_", "progress", "err"}
		}
		if len(lhs) != len(callStatement.Lhs) {
			return reject()
		}
		for j, name := range lhs {
			if !ident(callStatement.Lhs[j], name) {
				return reject()
			}
		}
		pending := "if err != nil { return progress, false, err }"
		if p.Result.Type == lang.Bool {
			pending = "if err != nil { return progress, false, false, err }"
		}
		if !sameSyntax(clause.Body[1], statement(pending)) || !sameSyntax(clause.Body[2], statement(fmt.Sprintf("s.position = %d", i+1))) {
			return reject()
		}
		done := i+1 == len(p.Actions)
		success := fmt.Sprintf("return progress, %t, nil", done)
		if p.Result.Type == lang.Bool {
			success = fmt.Sprintf("return progress, %t, %t, nil", done && p.Result.Bool, done)
		}
		if !sameSyntax(clause.Body[3], statement(success)) {
			return reject()
		}
		actions = append(actions, action)
	}
	return actions, nil
}

// RecognizeDirectGraph checks the native terminal convention and recovers
// every host operand before exposing its implicit return as a graph address.
func RecognizeDirectGraph(code []byte, p lang.Program, binding Binding) ([]lang.Instruction, error) {
	actions, err := Recognize(code, p, binding)
	if err != nil {
		return nil, err
	}
	graph := make([]lang.Instruction, 0, len(actions)+1)
	for pc, a := range actions {
		graph = append(graph, lang.Instruction{Kind: "action", Action: a, Next: pc + 1})
	}
	return append(graph, lang.Instruction{Kind: "return", Value: p.Result}), nil
}
