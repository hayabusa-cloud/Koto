// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"fmt"
	"go/ast"
	"go/token"
	"math"
	"strings"
)

type streamOperands struct {
	publish string
	key     string
	retire  string
}

// Translate the calls and their operands in source order.
func completionCalls(stmts []ast.Stmt, operands streamOperands) (string, error) {
	var parts []string
	for _, stmt := range stmts {
		if branch, ok := stmt.(*ast.IfStmt); ok {
			if branch.Init != nil || branch.Else != nil {
				return "", fmt.Errorf("unsupported completion conditional")
			}
			var predicate string
			switch syntax(branch.Cond) {
			case "ok":
				predicate = "found"
			case "!ok":
				predicate = "!found"
			case "cqe.HasMore()":
				predicate = "continues"
			case "!cqe.HasMore()":
				predicate = "!continues"
			default:
				return "", fmt.Errorf("unsupported completion guard %s", syntax(branch.Cond))
			}
			body, err := completionCalls(branch.Body.List, operands)
			if err != nil {
				return "", err
			}
			parts = append(parts, "(if "+predicate+" then "+body+" else [])")
			continue
		}
		switch syntax(stmt) {
		case operands.publish:
			parts = append(parts, "[.publish "+operands.key+"]")
		case "b.routes.Delete(tok)":
			parts = append(parts, "[.removeRoute q.token]")
		case operands.retire:
			parts = append(parts, "[.retireContext q.token]")
		default:
			return "", fmt.Errorf("unsupported completion action %s", syntax(stmt))
		}
	}
	if len(parts) == 0 {
		return "[]", nil
	}
	return strings.Join(parts, " ++ "), nil
}

func flagConstant(file *ast.File, name string) (uint64, error) {
	for _, d := range file.Decls {
		group, ok := d.(*ast.GenDecl)
		if !ok || group.Tok != token.CONST {
			continue
		}
		for _, spec := range group.Specs {
			v := spec.(*ast.ValueSpec)
			if len(v.Names) == 1 && v.Names[0].Name == name && len(v.Values) == 1 && v.Type == nil {
				return unsigned(syntax(v.Values[0]))
			}
		}
	}
	return 0, fmt.Errorf("missing Linux CQE flag %s", name)
}

func completionFlag(extended, flags, linux *ast.File) (string, error) {
	body, err := method(extended, "c *ExtCQE", "HasMore", "func() bool")
	if err != nil {
		return "", err
	}
	call, err := returned(body)
	if err != nil || call != "cqeHasMore(c.Flags)" {
		return "", fmt.Errorf("expected ExtCQE.HasMore to project its flags")
	}
	flagBody, err := routine(flags, "cqeHasMore", "func(flags uint32) bool")
	if err != nil {
		return "", err
	}
	if len(flagBody.List) != 1 {
		return "", fmt.Errorf("expected one CQE flag test")
	}
	ret, ok := flagBody.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return "", fmt.Errorf("expected a returned flag comparison")
	}
	cmp, ok := ret.Results[0].(*ast.BinaryExpr)
	if !ok || (cmp.Op != token.NEQ && cmp.Op != token.EQL) || syntax(cmp.Y) != "0" {
		return "", fmt.Errorf("expected a flag comparison with zero")
	}
	mask, ok := cmp.X.(*ast.BinaryExpr)
	if !ok || mask.Op != token.AND || syntax(mask.X) != "flags" {
		return "", fmt.Errorf("expected a bitwise CQE mask")
	}
	name, ok := mask.Y.(*ast.Ident)
	if !ok {
		return "", fmt.Errorf("expected a named Linux CQE flag")
	}
	value, err := flagConstant(linux, name.Name)
	if err != nil || value > math.MaxUint32 {
		return "", fmt.Errorf("invalid uint32 CQE flag %s", name.Name)
	}
	op := "!="
	if cmp.Op == token.EQL {
		op = "=="
	}
	return fmt.Sprintf("(f &&& %d) %s 0", value, op), nil
}

func stream(files []*ast.File) (string, error) {
	backend, extended, flags, linux := files[0], files[1], files[2], files[3]
	if backend.Name.Name != "urex" || extended.Name.Name != "uring" || flags.Name.Name != "uring" || linux.Name.Name != "uring" {
		return "", fmt.Errorf("urex expects the stream backend followed by the uring extended CQE, flags and Linux constants")
	}
	flag, err := completionFlag(extended, flags, linux)
	if err != nil {
		return "", err
	}
	write, err := method(backend, "b *StreamBackend", "writeStreamCompletion", "func(dst *takt.StreamCompletion[CQEResult], cqe *uring.ExtCQE) bool")
	if err != nil {
		return "", err
	}
	if len(write) < 3 || syntax(write[0]) != "tok := loadToken(cqe.Ext)" || syntax(write[len(write)-1]) != "return ok" {
		return "", fmt.Errorf("unsupported stream route lookup or return")
	}
	var operands streamOperands
	switch syntax(write[1]) {
	case "route, ok := b.routes.Load(tok)":
		operands = streamOperands{
			publish: "*dst = streamCompletionFromCQE(takt.NewRouteID(tok, route.generation), cqe)",
			key:     "⟨q.token, q.generation⟩",
			retire:  "b.backend.retirePolledContext(cqe)",
		}
	case "id, ok := b.routes.Load(tok)":
		if len(files) == 5 {
			return "", fmt.Errorf("control custody requires the stream backend that passes the complete CQE to retirement")
		}
		operands = streamOperands{
			publish: "*dst = streamCompletionFromCQE(id, cqe)",
			key:     "q",
			retire:  "b.backend.retirePolledContext(cqe.Ext)",
		}
	default:
		return "", fmt.Errorf("unsupported stream route lookup %s", syntax(write[1]))
	}
	dataCalls, err := completionCalls(write[2:len(write)-1], operands)
	if err != nil {
		return "", err
	}
	cleanup, err := method(backend, "b *StreamBackend", "releaseControlCQE", "func(cqe *uring.ExtCQE)")
	if err != nil {
		return "", err
	}
	controlCalls, err := completionCalls(cleanup, operands)
	if err != nil {
		return "", err
	}
	proof := fmt.Sprintf(`open Koto.Lifetime Koto.StreamRetirement
def sourceMore (f : BitVec 32) : Bool := %s
theorem flag_exact (f : BitVec 32) : sourceMore f = more f := masked_more f
def extracted (q : Key) : Kind → Bool → Bool → List Invocation
  | .stream, found, continues => %s
  | .control, _, continues => %s
theorem invocations_exact (q : Key) (k : Kind) (found : Bool) (f : BitVec 32) :
    extracted q k found (sourceMore f) = invocations q k found (more f) := by
  rw [flag_exact]
  cases k <;> cases found <;> cases more f <;> rfl
theorem source_refines (loans : Loans) (q : Key) (s : State) (live : q ∈ s.live)
    (k : Kind) (found : Bool) (f : BitVec 32) :
    Step loans s (.cqe q (more f))
      (account q s ((extracted q k found (sourceMore f)).map Invocation.action)) := by
  rw [invocations_exact, actions_of_invocations]
  exact Koto.StreamRetirement.step loans live k found f
#koto_audit invocations_exact
#koto_audit source_refines
`, flag, dataCalls, controlCalls)
	if len(files) == 5 {
		custody, err := controlCustody(backend, files[4])
		if err != nil {
			return "", err
		}
		proof += custody
	}
	return proof, nil
}
