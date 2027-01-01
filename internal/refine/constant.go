// ©Hayabusa Cloud Co., Ltd. 2027. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package refine

import (
	"go/ast"
	"go/token"
	"go/types"
)

// When go/types recovers from a missing index in an array literal, the
// inferred length can still be an integer. In an open package, follow only
// the declarations used by the extracted operand. Match objects by scope.
func (values *goBindings) indexOrigins(files []*ast.File) {
	values.origins = make(map[types.Object]ast.Expr)
	for _, file := range files {
		for node := range ast.Preorder(file) {
			switch n := node.(type) {
			case *ast.GenDecl:
				var init *ast.ValueSpec
				for _, spec := range n.Specs {
					s, ok := spec.(*ast.ValueSpec)
					if !ok {
						continue
					}
					// An omitted const initializer repeats the last explicit one.
					if n.Tok != token.CONST || len(s.Values) != 0 || init == nil {
						init = s
					}
					for i, id := range s.Names {
						values.bindOrigin(id, init.Type, init.Values, i)
					}
				}
			case *ast.AssignStmt:
				if n.Tok != token.DEFINE {
					continue
				}
				for i, lhs := range n.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						values.bindOrigin(id, nil, n.Rhs, i)
					}
				}
			case *ast.Field:
				for _, id := range n.Names {
					values.origins[values.Defs[id]] = n.Type
				}
			case *ast.TypeSpec:
				values.origins[values.Defs[n.Name]] = n.Type
			case *ast.FuncDecl:
				values.origins[values.Defs[n.Name]] = n.Type
			}
		}
	}
}

func (values *goBindings) bindOrigin(id *ast.Ident, typ ast.Expr, rhs []ast.Expr, i int) {
	obj := values.Defs[id]
	if obj == nil {
		return // A short declaration can also assign to an existing variable.
	}
	_, variable := obj.(*types.Var)
	switch {
	case variable && typ != nil:
		values.origins[obj] = typ
	case len(rhs) == 1:
		values.origins[obj] = rhs[0] // One call can supply several values.
	case i < len(rhs):
		values.origins[obj] = rhs[i]
	}
}

// An unresolved call can make Go evaluate a len or cap operand even when
// the partial type checker reports a constant. Conversions alone cannot.
func (values *goBindings) mayEvaluate(lit *ast.CompositeLit) bool {
	for n := range ast.Preorder(lit) {
		switch x := n.(type) {
		case *ast.CallExpr:
			if !values.Types[x.Fun].IsType() && values.Types[x].Value == nil {
				return true
			}
		case *ast.UnaryExpr:
			if x.Op == token.ARROW {
				return true
			}
		}
	}
	return false
}

// Recognize arrays by their underlying type, but follow the source of the
// bound. A recovered length can hide a missing index in a type declaration.
func (values *goBindings) arrayBounds(lit *ast.CompositeLit, inline bool) []ast.Expr {
	typ := values.TypeOf(lit)
	if lit.Type == nil || typ == nil {
		return nil
	}
	if _, ok := typ.Underlying().(*types.Array); !ok || inline && values.mayEvaluate(lit) {
		return nil
	}
	bounds := []ast.Expr{lit.Type}
	array, ok := lit.Type.(*ast.ArrayType)
	if !ok {
		return bounds
	}
	if _, inferred := array.Len.(*ast.Ellipsis); inferred {
		for _, elt := range lit.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				bounds = append(bounds, kv.Key)
			}
		}
	}
	return bounds
}

func (values *goBindings) unresolved(expr ast.Expr) *ast.Ident {
	if values.origins == nil {
		return nil
	}
	seen := make(map[ast.Expr]bool)
	pending := []ast.Expr{expr}
	var missing *ast.Ident
	for len(pending) != 0 && missing == nil {
		last := len(pending) - 1
		node := pending[last]
		pending = pending[:last]
		ast.Inspect(node, func(n ast.Node) bool {
			if missing != nil {
				return false
			}
			switch x := n.(type) {
			case *ast.CompositeLit:
				if bounds := values.arrayBounds(x, node == expr); bounds != nil {
					pending = append(pending, bounds...)
					return false
				}
			case *ast.Ident:
				if x.Name == "_" || values.Defs[x] != nil {
					return false
				}
				obj := values.Uses[x]
				if obj == nil {
					missing = x
				} else if origin := values.origins[obj]; origin != nil && !seen[origin] {
					seen[origin] = true
					pending = append(pending, origin)
				}
			}
			return true
		})
	}
	return missing
}
