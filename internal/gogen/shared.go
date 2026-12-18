// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// Some protocols first collect an ordered row, then publish a single
// decision to several peers. The decision has no effects and no partial
// arithmetic. Until the final read, its speculative value is never used.
func sharedBody(p *lang.Protocol, b Binding, layout lang.PortLayout) string {
	count := len(layout.Cells)
	last := len(p.Code) - 1
	if b.native == nil || count < 2 || count >= last || count != layout.Width {
		return ""
	}
	sizes := make([]uint32, count)
	var labels []string
	for i, cell := range layout.Cells {
		op := p.Code[i]
		if b.native[i].name != "read" || op.Size != p.Code[0].Size || cell != i || b.native[i].args[0] != b.native[0].args[0]+i {
			return ""
		}
		sizes[i] = op.Size
		labels = append(labels, fmt.Sprint(i))
	}
	decision := p.Code[last].Value
	sends := 0
	for _, op := range p.Code[count:last] {
		if op.Op == "send" {
			if op.Value != decision {
				return ""
			}
			sends++
		}
	}
	if sends < 2 {
		return ""
	}
	w := forwardRank(decision, sizes)
	if w.Op != "case" || w.Args[0].Op != "input" || w.Args[1].Op != "input" || w.Args[2].Op != "input" {
		return ""
	}
	var out strings.Builder
	value := (&expression{b: &out, cells: layout.Cells}).value(w)
	fmt.Fprintf(&out, `switch s.position {
	case %s:
		var input uint32
		input,progress,err=host.read(int(s.position)+%d)
		if err==nil {
			if input>=%d { s.position=^uint32(0);return progress,0,false,machineInvalid{} }
			s.data[s.position]=input
		}
	`, strings.Join(labels, ","), b.native[0].args[0], sizes[0])
	for i := count; i < last; i++ {
		arg := ""
		if p.Code[i].Op == "send" {
			arg = value
		}
		fmt.Fprintf(&out, "case %d: progress,err=host.%s\n", i, b.portCall(i, p.Code[i], arg))
	}
	fmt.Fprintf(&out, `case %d:return 0,%s,true,nil
	default:return 0,0,false,machineInvalid{}
	}
	if err==nil {s.position++}
	if s.position==%d {return progress,%s,true,nil}
	return progress,0,false,err
	}
	`, last, value, last, value)
	return out.String()
}

// Unfold only the checked shared form. Keep the actual decision and all
// literal host arguments for the ordinary operand and peer readers.
func expandShared(code []byte, p *lang.Protocol) ([]byte, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "shared.go", code, 0)
	if err != nil {
		return nil, err
	}
	bad := fmt.Errorf("invalid shared protocol control")
	if len(f.Decls) != 4 {
		return nil, bad
	}
	fn, ok := f.Decls[3].(*ast.FuncDecl)
	if !ok || fn.Body == nil {
		return nil, bad
	}
	body := fn.Body.List
	if len(body) == 2 {
		return code, nil
	}
	if len(body) != 6 {
		return nil, bad
	}
	sw, ok := body[2].(*ast.SwitchStmt)
	if !ok || sw.Init != nil || sw.Tag == nil || !sameSyntax(sw.Tag, statement("switch s.position {}").(*ast.SwitchStmt).Tag) {
		return nil, bad
	}
	last := len(p.Code) - 1
	layout := p.Storage()
	regs := layout.Cells
	count := len(regs)
	cases := sw.Body.List
	if count < 2 || count != layout.Width || count >= last || len(cases) != last-count+3 {
		return nil, bad
	}
	group, ok := cases[0].(*ast.CaseClause)
	if !ok || len(group.List) != count || len(group.Body) != 3 {
		return nil, bad
	}
	assign, ok := group.Body[1].(*ast.AssignStmt)
	if !ok || len(assign.Rhs) != 1 {
		return nil, bad
	}
	call, ok := assign.Rhs[0].(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil, bad
	}
	add, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok {
		return nil, bad
	}
	base, ok := natural(add.Y)
	if !ok || uint64(base)+uint64(count) > 1<<31 {
		return nil, bad
	}
	equal := func(xs []ast.Stmt, want string) bool {
		return sameSyntax(&ast.BlockStmt{List: xs}, statement("{"+want+"}"))
	}
	guard := fmt.Sprintf("if input >= %d { s.position = ^uint32(0); return progress,0,false,machineInvalid{} };", p.Code[0].Size)
	if !equal(group.Body, fmt.Sprintf("var input uint32; input,progress,err=host.read(int(s.position)+%d); if err==nil { %s s.data[s.position]=input }", base, guard)) ||
		!equal(body[3:], fmt.Sprintf("if err==nil { s.position++ }; if s.position==%d {return progress,v0,true,nil};return progress,0,false,err", last)) {
		return nil, bad
	}
	// In this form a rank is one comparison of allocated input cells.
	// readRank also rules out effects in the speculative computation.
	word, _, ok := readRank([]ast.Stmt{body[0], body[1], statement("return progress,v0,true,nil")}, true)
	if !ok || word.Op != "case" {
		return nil, bad
	}
	for _, a := range word.Args {
		if a.Op != "input" || int(a.N) >= count {
			return nil, bad
		}
	}
	var out []ast.Stmt
	for i, label := range group.List {
		if !literal(label, i) || p.Code[i].Op != "recv" || p.Code[i].Size != p.Code[0].Size || regs[i] != i {
			return nil, bad
		}
		text := fmt.Sprintf("{var input uint32;input,progress,err=host.read(%d);if err!=nil{return progress,0,false,err};%s s.data[%d]=input;s.position=%d;return progress,0,false,nil}", int(base)+i, guard, i, i+1)
		out = append(out, &ast.CaseClause{List: []ast.Expr{label}, Body: statement(text).(*ast.BlockStmt).List})
	}
	for i := count; i < last; i++ {
		c, ok := cases[i-count+1].(*ast.CaseClause)
		if !ok || len(c.Body) != 1 || p.Code[i].Op == "recv" {
			return nil, bad
		}
		if p.Code[i].Op == "send" {
			c.Body = append([]ast.Stmt{body[0], body[1]}, c.Body...)
		}
		end := "return progress,0,false,nil"
		if i+1 == last {
			end = "fallthrough"
		}
		c.Body = append(c.Body, statement("if err!=nil{return progress,0,false,err}"), statement(fmt.Sprintf("s.position=%d", i+1)), statement(end))
		out = append(out, c)
	}
	ret, ok := cases[len(cases)-2].(*ast.CaseClause)
	if !ok || !equal(ret.Body, "return 0,v0,true,nil") {
		return nil, bad
	}
	invalid, ok := cases[len(cases)-1].(*ast.CaseClause)
	if !ok || len(invalid.List) != 0 || !equal(invalid.Body, "return 0,0,false,machineInvalid{}") {
		return nil, bad
	}
	ret.Body = []ast.Stmt{body[0], body[1], statement("return progress,v0,true,nil")}
	sw.Body.List = append(out, ret)
	fn.Body.List = []ast.Stmt{sw, invalid.Body[0]}
	var expanded bytes.Buffer
	err = format.Node(&expanded, token.NewFileSet(), f)
	return expanded.Bytes(), err
}
