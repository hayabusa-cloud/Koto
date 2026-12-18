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

// RecognizePort checks the control around each host call. Its output is the
// rank computation read from Go, with physical cell numbers. Lean compares
// that computation with the source expression under the checked allocation.
func RecognizePort(code []byte, p *lang.Protocol, b Binding) ([]*lang.Word, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "target.go", code, 0)
	if err != nil {
		return nil, err
	}
	layout := p.Storage()
	cases, ok := portCases(f, b, layout.Width)
	if !ok || len(cases) != len(p.Code) {
		return nil, fmt.Errorf("expected the direct protocol machine and one case per instruction")
	}
	words := make([]*lang.Word, len(cases))
	reg := 0
	for i, node := range cases {
		op := p.Code[i]
		clause, ok := node.(*ast.CaseClause)
		if !ok || len(clause.List) != 1 || !literal(clause.List[0], i) {
			return nil, fmt.Errorf("expected protocol case %d", i)
		}
		cell := -1
		if op.Op == "recv" {
			if layout.Cells[reg] < layout.Width {
				cell = layout.Cells[reg]
			}
			reg++
		}
		word, ok := portCase(clause.Body, op, b, cell, i+1, len(cases)-1)
		if !ok {
			return nil, fmt.Errorf("protocol case %d does not implement %s", i, op.Key())
		}
		words[i] = word
	}
	return words, nil
}

// Remove just the cases. Compare everything else, including the receiver,
// invalid-state behavior and the absence of extra fields or declarations.
func portCases(f *ast.File, b Binding, width int) ([]ast.Stmt, bool) {
	if len(f.Decls) != 4 {
		return nil, false
	}
	fn, ok := f.Decls[3].(*ast.FuncDecl)
	if !ok || fn.Body == nil || len(fn.Body.List) != 2 {
		return nil, false
	}
	sw, ok := fn.Body.List[0].(*ast.SwitchStmt)
	if !ok {
		return nil, false
	}
	cases := sw.Body.List
	sw.Body.List = nil
	bank := ""
	if width > 0 {
		bank = fmt.Sprintf("; data [%d]uint32", width)
	}
	pattern := fmt.Sprintf(`package %[1]s
type %[2]s struct { position uint32 %[3]s }
type %[2]sInvalid struct{}
func (%[2]sInvalid) Error() string { return "invalid protocol reply or position" }
func (s *%[2]s) Step(host *%[4]s) (progress uint64, result uint32, done bool, err error) {
	switch s.position {}
	return 0, 0, false, %[2]sInvalid{}
}`, b.Package, b.Machine, bank, b.Host)
	want, err := parser.ParseFile(token.NewFileSet(), "machine.go", pattern, 0)
	return cases, err == nil && sameSyntax(f, want)
}

// Substitute a hole at the unique observable operand. The remaining
// statements must implement exactly one action, or the final return.
func portCase(body []ast.Stmt, op lang.Port, b Binding, cell, next, terminal int) (*lang.Word, bool) {
	var word *lang.Word
	if op.Value != nil {
		var ok bool
		word, body, ok = readRank(body, op.Op == "return")
		if !ok {
			return nil, false
		}
	}
	want := "return progress, rank, true, nil"
	if op.Op != "return" {
		arg := ""
		if op.Op == "send" {
			arg = "rank"
		}
		want = fmt.Sprintf("progress, err = host.%s; if err != nil { return progress, 0, false, err };", b.portCall(next-1, op, arg))
		if op.Op == "recv" {
			want = "var input uint32; input, " + want
			want += fmt.Sprintf("if input >= %d { s.position = ^uint32(0); return progress, 0, false, %sInvalid{} };", op.Size, b.Machine)
			if cell >= 0 {
				want += fmt.Sprintf("s.data[%d] = input;", cell)
			}
		}
		want += fmt.Sprintf("s.position = %d;", next)
		if next == terminal {
			want += "fallthrough"
		} else {
			want += "return progress, 0, false, nil"
		}
	}
	return word, sameSyntax(&ast.BlockStmt{List: body}, statement("{"+want+"}"))
}

// Only cell reads may be repeated. Consuming each temporary exactly once
// prevents hidden computations and keeps the recovered tree linear in size.
type temporaries map[string]*lang.Word

func readRank(body []ast.Stmt, result bool) (*lang.Word, []ast.Stmt, bool) {
	env := make(temporaries)
	for i := 0; len(body) > 0; i++ {
		def, ok := body[0].(*ast.AssignStmt)
		if !ok || def.Tok != token.DEFINE {
			break
		}
		name := "v" + strconv.Itoa(i)
		if len(def.Lhs) != 1 || !ident(def.Lhs[0], name) || len(def.Rhs) != 1 {
			return nil, nil, false
		}
		body = body[1:]
		var branch *ast.IfStmt
		if len(body) != 0 {
			branch, _ = body[0].(*ast.IfStmt)
		}
		if branch != nil {
			env[name] = env.conditional(name, def.Rhs[0], branch)
			body = body[1:]
		} else {
			env[name] = env.arithmetic(def.Rhs[0])
		}
		if env[name] == nil {
			return nil, nil, false
		}
	}
	if len(body) == 0 {
		return nil, nil, false
	}
	var operand *ast.Expr
	if result {
		r, ok := body[0].(*ast.ReturnStmt)
		if !ok || len(r.Results) != 4 {
			return nil, nil, false
		}
		operand = &r.Results[1]
	} else {
		a, ok := body[0].(*ast.AssignStmt)
		if !ok || len(a.Rhs) != 1 {
			return nil, nil, false
		}
		call, ok := a.Rhs[0].(*ast.CallExpr)
		if !ok || len(call.Args) == 0 {
			return nil, nil, false
		}
		// The rank comes last. The surrounding syntax check still requires
		// exactly the bound arguments (none for an ordinary port).
		operand = &call.Args[len(call.Args)-1]
	}
	w := env.take(*operand)
	*operand = ast.NewIdent("rank")
	return w, body, w != nil && len(env) == 0
}

func literal(e ast.Expr, n int) bool {
	x, ok := e.(*ast.BasicLit)
	return ok && x.Kind == token.INT && x.Value == strconv.Itoa(n)
}

func natural(e ast.Expr) (uint32, bool) {
	x, ok := e.(*ast.BasicLit)
	if !ok || x.Kind != token.INT {
		return 0, false
	}
	n, err := strconv.ParseUint(x.Value, 10, 32)
	return uint32(n), err == nil && strconv.FormatUint(n, 10) == x.Value
}

func (env temporaries) take(e ast.Expr) *lang.Word {
	switch x := e.(type) {
	case *ast.Ident:
		w := env[x.Name]
		delete(env, x.Name)
		return w
	case *ast.IndexExpr:
		sel, ok := x.X.(*ast.SelectorExpr)
		i, valid := natural(x.Index)
		if ok && ident(sel.X, "s") && sel.Sel.Name == "data" && valid {
			return &lang.Word{Op: "input", N: i}
		}
	}
	return nil
}

func (env temporaries) operation(op string, n, m ast.Expr, args ...ast.Expr) *lang.Word {
	w := &lang.Word{Op: op}
	var ok bool
	if w.N, ok = natural(n); !ok {
		return nil
	}
	if m != nil {
		if w.M, ok = natural(m); !ok {
			return nil
		}
	}
	for _, arg := range args {
		x := env.take(arg)
		if x == nil {
			return nil
		}
		w.Args = append(w.Args, x)
	}
	return w
}

func (env temporaries) arithmetic(e ast.Expr) *lang.Word {
	switch x := e.(type) {
	case *ast.CallExpr:
		if ident(x.Fun, "uint32") && !x.Ellipsis.IsValid() && len(x.Args) == 1 {
			return env.operation("lit", x.Args[0], nil)
		}
	case *ast.BinaryExpr:
		left, _ := ast.Unparen(x.X).(*ast.BinaryExpr)
		switch x.Op {
		case token.ADD:
			if left != nil && left.Op == token.MUL {
				return env.operation("pair", left.Y, nil, left.X, x.Y)
			}
			return env.operation("offset", x.X, nil, x.Y)
		case token.REM:
			if left != nil && left.Op == token.QUO {
				return env.operation("field", left.Y, x.Y, left.X)
			}
		}
	}
	return nil
}

func (env temporaries) conditional(name string, initial ast.Expr, branch *ast.IfStmt) *lang.Word {
	test, ok := branch.Cond.(*ast.BinaryExpr)
	if !ok || branch.Init != nil || branch.Else != nil || len(branch.Body.List) != 1 {
		return nil
	}
	set, ok := branch.Body.List[0].(*ast.AssignStmt)
	if !ok || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || !ident(set.Lhs[0], name) || len(set.Rhs) != 1 {
		return nil
	}
	if test.Op == token.LSS {
		return env.operation("case", test.Y, nil, test.X, set.Rhs[0], initial)
	}
	// Truncated subtraction is zero below the interval. Both occurrences
	// of the tested operand and of the offset must agree.
	mod, ok := set.Rhs[0].(*ast.BinaryExpr)
	if !ok || mod.Op != token.REM || test.Op != token.GEQ {
		return nil
	}
	sub, ok := ast.Unparen(mod.X).(*ast.BinaryExpr)
	if !ok || sub.Op != token.SUB || !sameSyntax(sub.X, test.X) || !sameSyntax(sub.Y, test.Y) {
		return nil
	}
	zero := env.arithmetic(initial)
	if zero == nil || zero.Op != "lit" || zero.N != 0 {
		return nil
	}
	return env.operation("payload", test.Y, mod.Y, test.X)
}
