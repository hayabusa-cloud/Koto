// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"math"
	"strings"
)

// The contract starts after header decoding, with x denoting c.input.
// Extract the continuation opcode and both credit comparisons. Match the
// surrounding branch and the entire remaining method to preserve their order.
const frameSuffix = `package pattern
func suffix() {
	if x.opcode >= 8 {
		if !x.fin || x.length > 125 { return ErrPayloadLimit }
	} else {
		if x.opcode == 0 {
			if !c.messageOpen { return ErrProtocolViolation }
		} else {
			if c.messageOpen { return ErrProtocolViolation }
			c.messageOpen, c.messageBegin, c.messageOpcode = true, true, x.opcode
			c.messageBytes = 0
			c.utf = utf8State{}
			c.assembly = c.assembly[:0]
		}
		if x.length > uint64(c.opts.MaxMessage) - c.messageBytes { return ErrMessageTooLong }
		c.messageBytes += x.length
		if c.opts.AssemblyBytes > 0 && c.messageBytes > uint64(cap(c.assembly)) { return ErrBufferFull }
	}
	if x.masked { copy(x.key[:], h[pos:pos+4]) }
	x.left, x.parsed = x.length, true
	return nil
}`

func upperComparison(expr ast.Expr) (*ast.BinaryExpr, string, error) {
	test, ok := expr.(*ast.BinaryExpr)
	if ok {
		switch test.Op {
		case token.GTR:
			return test, ">", nil
		case token.GEQ:
			return test, "≥", nil
		}
	}
	return nil, "", fmt.Errorf("expected an upper-bound comparison")
}

func continuationOpcode(fset *token.FileSet, files []*ast.File, operand ast.Expr) (uint8, error) {
	// The supplied files can omit unrelated parts of the package. Ask Go for
	// the constant at this use, where a local declaration can shadow a package name.
	info := types.Info{Types: make(map[ast.Expr]types.TypeAndValue)}
	config := types.Config{GoVersion: "go1.27", Error: func(error) {}}
	_, _ = config.Check(files[0].Name.Name, fset, files, &info)
	if v := info.Types[operand].Value; v != nil && v.Kind() == constant.Int {
		if n, ok := constant.Uint64Val(v); ok && n <= math.MaxUint8 {
			return uint8(n), nil
		}
	}
	return 0, fmt.Errorf("continuation opcode %s must resolve to a constant byte in the supplied files", syntax(operand))
}

func receiverDefer(prefix []ast.Stmt) *ast.DeferStmt {
	var deferred *ast.DeferStmt
	ast.Inspect(&ast.BlockStmt{List: prefix}, func(node ast.Node) bool {
		switch stmt := node.(type) {
		case *ast.FuncLit:
			return false // Deferred calls belong to the nested function.
		case *ast.DeferStmt:
			deferred = stmt
		}
		return deferred == nil
	})
	return deferred
}

func frameAdmission(fset *token.FileSet, files []*ast.File) (string, error) {
	body, err := method(files[0], "c *Conn", "parseHeader", "func() error")
	if err != nil {
		return "", err
	}
	pattern, err := parser.ParseFile(token.NewFileSet(), "", frameSuffix, 0)
	if err != nil {
		return "", err
	}
	for i, stmt := range body {
		split, ok := stmt.(*ast.IfStmt)
		if !ok || syntax(split.Cond) != "x.opcode >= 8" {
			continue
		}
		if deferred := receiverDefer(body[:i]); deferred != nil {
			return "", fmt.Errorf("%s: parseHeader defer before frame admission can change the state on return", fset.Position(deferred.Defer))
		}
		data, ok := split.Else.(*ast.BlockStmt)
		if !ok || len(data.List) != 4 {
			break
		}
		branch, ok := data.List[0].(*ast.IfStmt)
		if !ok {
			break
		}
		tag, ok := branch.Cond.(*ast.BinaryExpr)
		if !ok {
			break
		}
		maximum, _, err := guarded(data.List[1])
		if err != nil {
			return "", err
		}
		assembly, _, err := guarded(data.List[3])
		if err != nil {
			return "", err
		}
		both, ok := assembly.(*ast.BinaryExpr)
		if !ok || both.Op != token.LAND {
			break
		}
		maxTest, maxOp, err := upperComparison(maximum)
		if err != nil {
			return "", err
		}
		capTest, capOp, err := upperComparison(both.Y)
		if err != nil {
			return "", err
		}
		opcode, err := continuationOpcode(fset, files, tag.Y)
		if err != nil {
			return "", err
		}
		// Match the unchanged control flow around the three extracted operands.
		tag.Y = &ast.BasicLit{Kind: token.INT, Value: "0"}
		maxTest.Op, capTest.Op = token.GTR, token.GTR
		if syntax(&ast.BlockStmt{List: body[i:]}) != syntax(pattern.Decls[0].(*ast.FuncDecl).Body) {
			break
		}
		return strings.NewReplacer("@opcode@", fmt.Sprint(opcode), "@max@", maxOp, "@cap@", capOp).Replace(frameProof), nil
	}
	return "", fmt.Errorf("unsupported parsed frame admission or message-state update")
}

const frameProof = `
def isContinuation (opcode : UInt8) : Bool := opcode == @opcode@

theorem continuation_exact (opcode : UInt8) : isContinuation opcode = (opcode == 0) := by rfl

def extractedCharge (c : Limits) (used size : UInt64) : Option UInt64 :=
  if size @max@ c.maximum - used then none else
    let spent := used + size
    if c.assembling && spent @cap@ c.capacity then none else some spent

theorem charge_refines (c : Limits) : Charges c (extractedCharge c) := reserve_exact c

def openData (c : Limits) (opcode : UInt8) : UInt64 → UInt64 → Option UInt64 :=
  if isContinuation opcode then extractedCharge c else fun _ _ => none

theorem source_frames (c : Limits) (q : State) (s : Registers) (used : UInt64) (frames : List Frame)
    (atCut : s.normalize = q.registers) (valid : used.toNat ≤ c.ceiling)
    (wire : ∀ f ∈ frames, Frame.valid f) :
    (∃ s' used', readFrames (openData c 0) extracted s used frames = some (s',used') ∧ s'.left = 0) ↔
      Completes q (c.ceiling-used.toNat) (payload (frames.map Frame.piece)) := by
  have dataCharge : Charges c (openData c 0) := by
    simpa [openData, continuation_exact] using charge_refines c
  exact frame_completion c dataCharge byte_refines atCut valid wire
#koto_audit continuation_exact
#koto_audit charge_refines
#koto_audit source_frames
`
