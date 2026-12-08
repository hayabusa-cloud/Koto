// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	_ "embed"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
)

// These bodies delimit the admitted projection. The reader extracts
// the count operations and decision guards before matching the other syntax.

//go:embed control-shape.go.txt
var controlGrammar string

type custodyProjection struct {
	borrow, drop        string
	outstanding, parked string
	nonempty, tracked   string
}

// Save recognized alternatives for Lean and replace each with its grammar
// token for structural comparison. All remaining statements must match.
func (p *custodyProjection) read(name string, body *ast.BlockStmt) {
	ast.Inspect(body, func(n ast.Node) bool {
		switch v := n.(type) {
		case *ast.IncDecStmt:
			if syntax(v.X) != "hold.pending" {
				return true
			}
			delta := "+ 1"
			if v.Tok == token.DEC {
				delta = "- 1"
			}
			switch name {
			case "retainControlTarget":
				p.borrow, v.Tok = delta, token.INC
			case "releaseControlTarget":
				p.drop, v.Tok = delta, token.DEC
			}
		case *ast.BinaryExpr:
			if v.Op != token.EQL && v.Op != token.NEQ {
				return true
			}
			positive := v.Op == token.NEQ
			switch syntax(v.X) {
			case "hold.pending":
				p.outstanding = "remaining != 0"
				if !positive {
					p.outstanding = "remaining == 0"
				}
			case "hold.terminal":
				p.parked = presence("h.terminal.isSome", positive)
			case "len(b.controlTargets)":
				p.nonempty = presence("nonempty", positive)
			case "ext.UserData[trackedControlOffset]":
				p.tracked = presence("marked", positive)
			default:
				return true
			}
			v.Op = token.NEQ
		}
		return true
	})
}

func presence(name string, nonzero bool) string {
	if nonzero {
		return name
	}
	return "!" + name
}

func holdShape(f *ast.File) string {
	for _, decl := range f.Decls {
		group, ok := decl.(*ast.GenDecl)
		if !ok || group.Tok != token.TYPE {
			continue
		}
		for _, spec := range group.Specs {
			t := spec.(*ast.TypeSpec)
			if t.Name.Name == "controlTargetHold" {
				return syntax(t)
			}
		}
	}
	return ""
}

func controlCustody(stream, file *ast.File) (string, error) {
	grammar, err := parser.ParseFile(token.NewFileSet(), "", controlGrammar, 0)
	if err != nil {
		return "", err
	}
	if file.Name.Name != "urex" || holdShape(file) != holdShape(grammar) {
		return "", fmt.Errorf("expected the urex signed control count and saved context")
	}
	var fields custodyProjection
	for _, decl := range grammar.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok {
			continue
		}
		var stmts []ast.Stmt
		switch {
		case fn.Recv == nil:
			body, err := routine(stream, fn.Name.Name, syntax(fn.Type))
			if err != nil {
				return "", err
			}
			stmts = body.List
		case fn.Name.Name == "observeCancel":
			stmts, err = method(stream, "b *StreamBackend", fn.Name.Name, syntax(fn.Type))
		default:
			stmts, err = method(file, "b *Backend", fn.Name.Name, syntax(fn.Type))
		}
		if err != nil {
			return "", err
		}
		body := &ast.BlockStmt{List: stmts}
		fields.read(fn.Name.Name, body)
		if syntax(body) != syntax(fn.Body) {
			return "", fmt.Errorf("unsupported control custody path in %s", fn.Name.Name)
		}
	}
	return fmt.Sprintf(`
namespace Koto.ControlCustody.Source

def sourceStep (limit : Nat) (slot : Option (Entry C)) : Event C → Option (Entry C) × Option C
  | .borrow =>
    let h := slot.getD ⟨0,none⟩
    (some {h with pending := (signed limit ((h.pending : Int) %s)).toNat}, none)
  | .drop =>
    let h := slot.getD ⟨0,none⟩
    let remaining := signed limit ((h.pending : Int) %s)
    if %s then (some {h with pending := remaining.toNat}, none)
    else (none, if %s then h.terminal else none)
  | .finish ctx =>
    match slot with
    | some h => (some {h with terminal := some ctx}, none)
    | none => (none, some ctx)

theorem step_exact {s : Entry C} {e : Event C} (fits : s.pending ≤ limit) (ok : Admits limit s e) :
    sourceStep limit (row s) e = step (row s) e := by
  cases e with
  | borrow => simp only [sourceStep, step, row_pending, signed_increment ok.2]
  | finish => rfl
  | drop =>
    cases h : ((row s).getD ⟨0,none⟩).terminal <;> by_cases z : s.pending - 1 = 0 <;>
      simp [sourceStep,step,row_pending,signed_decrement ok.2 fits,h,z]

def sourceEvents (nonempty marked : Bool) (target self observed : Nat) (ctx : C) :
    List (Event C) :=
  (if %s && %s && decide (target = observed) then [.drop] else []) ++
    (if self = observed then [.finish ctx] else [])

theorem terminal_events_exact (nonempty marked : Bool) (target self observed : Nat) (ctx : C)
    (trackedHasEntry : marked = true → nonempty = true) :
    sourceEvents nonempty marked target self observed ctx =
      terminalEvents (if marked then some target else none) self observed ctx := by
  cases nonempty <;> cases marked <;> by_cases hit : target = observed <;>
    simp_all [sourceEvents, terminalEvents]

theorem history_exact {s f : Entry C} (run : Run limit s es f) (fits : s.pending ≤ limit) :
    (replayWith (sourceStep limit) (row s) es).1 = row f ∧
      (released s).toList ++ (replayWith (sourceStep limit) (row s) es).2 = (released f).toList :=
  replayWith_exact (sourceStep limit) (fun h ok => (step_exact h ok).trans (step_refines ok)) run fits
#koto_audit terminal_events_exact
#koto_audit history_exact
end Koto.ControlCustody.Source
`, fields.borrow, fields.drop, fields.outstanding, fields.parked, fields.nonempty, fields.tracked), nil
}
