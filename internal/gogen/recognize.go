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

func literal(e ast.Expr, n int) bool {
	x, ok := e.(*ast.BasicLit)
	return ok && x.Kind == token.INT && x.Value == strconv.Itoa(n)
}

// Direct and graph machines share a host ABI. Recover their switch and calls
// from the saved syntax before checking the layout-specific control edges.
func stepCases(f *ast.File, binding Binding, terminal lang.Value, size int) ([][]ast.Stmt, bool) {
	if f.Name.Name != binding.Package || len(f.Decls) != 2 {
		return nil, false
	}
	header := fmt.Sprintf("package %s; type %s struct { position uint32 }; func (s *%s) Step(host *%s) (progress uint64, ", binding.Package, binding.Machine, binding.Machine, binding.Host)
	if terminal.Type == lang.Bool {
		header += "result bool, "
	}
	header += "done bool, err error) {}"
	want, err := parser.ParseFile(token.NewFileSet(), "header.go", header, 0)
	if err != nil || !sameSyntax(f.Decls[0], want.Decls[0]) {
		return nil, false
	}
	fn, ok := f.Decls[1].(*ast.FuncDecl)
	signature := want.Decls[1].(*ast.FuncDecl)
	if !ok || fn.Name.Name != "Step" || fn.Recv == nil || len(fn.Recv.List) != 1 || !sameSyntax(fn.Type, signature.Type) || fn.Body == nil || len(fn.Body.List) != 2 {
		return nil, false
	}
	receiver := fn.Recv.List[0]
	if len(receiver.Names) != 1 || receiver.Names[0].Name != "s" || !sameSyntax(receiver.Type, signature.Recv.List[0].Type) {
		return nil, false
	}
	sw, ok := fn.Body.List[0].(*ast.SwitchStmt)
	tag, _ := parser.ParseExpr("s.position")
	if !ok || sw.Init != nil || !sameSyntax(sw.Tag, tag) || len(sw.Body.List) != size || !matchesReturn(fn.Body.List[1], terminal.Type, "0", terminal, true) {
		return nil, false
	}
	cases := make([][]ast.Stmt, size)
	for pc, node := range sw.Body.List {
		clause, ok := node.(*ast.CaseClause)
		if !ok || len(clause.List) != 1 || !literal(clause.List[0], pc) {
			return nil, false
		}
		cases[pc] = clause.Body
	}
	return cases, true
}

func matchesReturn(stmt ast.Stmt, result lang.Type, progress string, value lang.Value, done bool) bool {
	ret, ok := stmt.(*ast.ReturnStmt)
	if !ok || len(ret.Results) < 3 {
		return false
	}
	first, rest := ret.Results[0], ret.Results[1:]
	if progress == "0" {
		if !literal(first, 0) {
			return false
		}
	} else if !ident(first, progress) {
		return false
	}
	if result == lang.Bool {
		if !ident(rest[0], strconv.FormatBool(done && value.Bool)) {
			return false
		}
		rest = rest[1:]
	}
	return len(rest) == 2 && ident(rest[0], strconv.FormatBool(done)) && ident(rest[1], "nil")
}

func matchesPending(stmt ast.Stmt, result lang.Type) bool {
	pending := "if err != nil { return progress, false, err }"
	if result == lang.Bool {
		pending = "if err != nil { return progress, false, false, err }"
	}
	return sameSyntax(stmt, statement(pending))
}

func (b Binding) methodKeys() map[string]string {
	keys := make(map[string]string, len(b.Methods))
	for key, method := range b.Methods {
		keys[method] = key
	}
	return keys
}

func recognizeCall(stmt ast.Stmt, p lang.Program, methods map[string]string) (lang.Action, bool, bool) {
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
	key := methods[selector.Sel.Name]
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
	lhs := assignment.Lhs
	receive := false
	if kind == "recv" && a.Payload == lang.Bool {
		if len(lhs) != 3 {
			return a, false, false
		}
		receive = ident(lhs[0], "value")
		if !receive && !ident(lhs[0], "_") {
			return a, false, false
		}
		lhs = lhs[1:]
	}
	if len(lhs) != 2 || !ident(lhs[0], "progress") || !ident(lhs[1], "err") {
		return a, false, false
	}
	return a, receive, true
}

// RecognizeDirect recovers the ordered actions of a straight-line machine.
// Every Boolean receive discards the payload and every commit advances by one.
func RecognizeDirect(code []byte, p lang.Program, binding Binding) ([]lang.Action, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "target.go", code, 0)
	if err != nil {
		return nil, err
	}
	reject := func() ([]lang.Action, error) {
		return nil, fmt.Errorf("target is outside the admitted direct-state-machine form")
	}
	cases, ok := stepCases(f, binding, p.Result, len(p.Actions))
	if !ok {
		return reject()
	}
	methods := binding.methodKeys()
	var actions []lang.Action
	for pc, body := range cases {
		if len(body) != 4 {
			return reject()
		}
		action, receive, ok := recognizeCall(body[0], p, methods)
		if !ok || receive || !matchesPending(body[1], p.Result.Type) ||
			!sameSyntax(body[2], statement(fmt.Sprintf("s.position = %d", pc+1))) ||
			!matchesReturn(body[3], p.Result.Type, "progress", p.Result, pc+1 == len(cases)) {
			return reject()
		}
		actions = append(actions, action)
	}
	return actions, nil
}

// RecognizeDirectGraph checks the native terminal convention and recovers
// every host operand before exposing its implicit return as a graph address.
func RecognizeDirectGraph(code []byte, p lang.Program, binding Binding) ([]lang.Instruction, error) {
	actions, err := RecognizeDirect(code, p, binding)
	if err != nil {
		return nil, err
	}
	graph := make([]lang.Instruction, 0, len(actions)+1)
	for pc, a := range actions {
		graph = append(graph, lang.Instruction{Kind: "action", Action: a, Next: pc + 1})
	}
	return append(graph, lang.Instruction{Kind: "return", Value: p.Result}), nil
}
