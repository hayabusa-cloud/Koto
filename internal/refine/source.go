// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package refine extracts selected Go host and wire operations into Lean.
// Only identifiers and numbers from the admitted syntax enter the proof.
package refine

import (
	"bytes"
	"context"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/process"
)

func syntax(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		return ""
	}
	return b.String()
}

func routine(f *ast.File, name, signature string) (*ast.BlockStmt, error) {
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if ok && fn.Recv == nil && fn.Name.Name == name && syntax(fn.Type) == signature && fn.Body != nil {
			return fn.Body, nil
		}
	}
	return nil, fmt.Errorf("expected %s with signature %s", name, signature)
}

func returned(body []ast.Stmt) (string, error) {
	if len(body) == 1 {
		if r, ok := body[0].(*ast.ReturnStmt); ok && len(r.Results) == 1 {
			return syntax(r.Results[0]), nil
		}
	}
	return "", fmt.Errorf("expected a single return expression")
}

// Source is one input from the selected Go package build.
type Source struct {
	Path string
	Data []byte
}

func Certificate(ctx context.Context, family string, inputs ...Source) (string, error) {
	switch family {
	case "urex":
		if len(inputs) != 4 && len(inputs) != 5 {
			return "", fmt.Errorf("urex requires four stream and uring source files, with optional backend.go for control custody")
		}
	case "websocket-text":
		if len(inputs) == 0 {
			return "", fmt.Errorf("websocket-text requires a receiver Go source file")
		}
	case "quic-vote-end", "quic-vote":
		if len(inputs) != 2 {
			return "", fmt.Errorf("%s requires the ballot receipt and reader Go files", family)
		}
	default:
		if len(inputs) != 1 {
			return "", fmt.Errorf("%s requires one Go source file", family)
		}
	}
	fset := token.NewFileSet()
	files := make([]*ast.File, len(inputs))
	var header strings.Builder
	header.WriteString("import Proof.Audit\n")
	for i, src := range inputs {
		file, err := parser.ParseFile(fset, src.Path, src.Data, 0)
		if err != nil {
			return "", err
		}
		files[i] = file
		fmt.Fprintf(&header, "-- Go source SHA-256: %x\n", sha256.Sum256(src.Data))
	}
	var declarations []*ast.File
	switch family {
	case "urex":
		declarations = files[1:4] // The CQE flag test and declarations belong to uring.
	case "http2", "websocket", "websocket-text", "quic", "quic-vote-end", "quic-vote":
		declarations = files
	}
	var constants *goConstants
	if len(declarations) > 0 {
		arch, values, err := targetConstants(ctx, fset, declarations, family == "quic-vote-end" || family == "quic-vote")
		if err != nil {
			return "", err
		}
		constants = values
		fmt.Fprintf(&header, "-- Go target: gc/%s\n", arch)
	}
	var err error
	var proof string
	switch family {
	case "iox":
		proof, err = classify(files[0])
	case "http2":
		proof, err = windows(files[0], constants)
	case "websocket":
		proof, err = masking(files[0], constants)
	case "websocket-text":
		proof, err = websocketText(fset, files, constants)
	case "quic":
		proof, err = widths(files[0], constants)
	case "quic-varint-decode":
		proof, err = varintDecode(files[0], "ConsumeVarint")
	case "quic-byte-field":
		proof, err = varintBytes(files[0])
	case "quic-vote-end", "quic-vote":
		proof, err = voteReceipt(files[0], constants)
		if err == nil && family == "quic-vote" {
			var reader string
			reader, err = voteReader(files[1], constants)
			proof += reader
		}
	case "urex":
		proof, err = stream(files, constants)
	default:
		return "", fmt.Errorf("select iox, http2, websocket, websocket-text, quic, quic-varint-decode, quic-byte-field, quic-vote-end, quic-vote or urex")
	}
	if err != nil {
		return "", err
	}
	return header.String() + proof, nil
}

func classify(file *ast.File) (string, error) {
	standardErrors := false
	for _, imp := range file.Imports {
		standardErrors = standardErrors || (imp.Path.Value == `"errors"` && imp.Name == nil)
	}
	if file.Name.Name != "iox" || !standardErrors {
		return "", fmt.Errorf("expected package iox with the standard errors import")
	}
	labels := map[string]string{"OutcomeOK": "ok", "OutcomeWouldBlock": "wouldBlock", "OutcomeMore": "more", "OutcomeFailure": "failure"}
	if !outcomeLabels(file, labels) {
		return "", fmt.Errorf("expected four distinct Outcome labels declared by iota")
	}
	for _, name := range []string{"WouldBlock", "More"} {
		b, err := routine(file, "Is"+name, "func(err error) bool")
		if err != nil {
			return "", err
		}
		value, err := returned(b.List)
		if err != nil || value != "errors.Is(err, Err"+name+")" {
			return "", fmt.Errorf("Is%s must test its declared sentinel with errors.Is", name)
		}
	}
	body, err := routine(file, "Classify", "func(err error) Outcome")
	if err != nil {
		return "", err
	}
	tests := map[string]string{"err == nil": "nilError", "IsWouldBlock(err)": "wouldBlock", "IsMore(err)": "more"}
	var rows []string
	var fallback string
	for i, stmt := range body.List {
		if i == len(body.List)-1 {
			result, _ := returned(body.List[i:])
			fallback = labels[result]
			break
		}
		branch, ok := stmt.(*ast.IfStmt)
		if !ok || branch.Init != nil || branch.Else != nil {
			return "", fmt.Errorf("unsupported Classify branch")
		}
		test := tests[syntax(branch.Cond)]
		result, _ := returned(branch.Body.List)
		if test == "" || labels[result] == "" {
			return "", fmt.Errorf("unsupported Classify test or return")
		}
		rows = append(rows, "(."+test+",."+labels[result]+")")
	}
	if fallback == "" {
		return "", fmt.Errorf("Classify requires a final outcome")
	}
	return fmt.Sprintf(`open Koto.HostObservation
def predicates : List (Test × Label) := [%s]
def extracted := dispatch .%s predicates
theorem predicate_order : predicates.map Prod.fst = [.nilError, .wouldBlock, .more] := by decide
theorem source_refines (e : Option ErrorReport) (l : Label) : extracted e = l ↔ Classified e l := by
  rw [← classify_iff]
  have eq : extracted e = classifier e := by
    cases e with
    | none => rfl
    | some e => cases e with | mk id block more => cases block <;> cases more <;> rfl
  rw [eq]
#koto_audit source_refines
`, strings.Join(rows, ","), fallback), nil
}

func outcomeLabels(file *ast.File, labels map[string]string) bool {
	unsignedByte, distinct := false, false
	for _, d := range file.Decls {
		group, ok := d.(*ast.GenDecl)
		if !ok {
			continue
		}
		switch group.Tok {
		case token.TYPE:
			for _, spec := range group.Specs {
				typ := spec.(*ast.TypeSpec)
				if typ.Name.Name == "Outcome" && syntax(typ.Type) == "uint8" {
					unsignedByte = true
				}
			}
		case token.CONST:
			if len(group.Specs) != len(labels) {
				continue
			}
			seen := map[string]bool{}
			for i, spec := range group.Specs {
				v := spec.(*ast.ValueSpec)
				if len(v.Names) != 1 || labels[v.Names[0].Name] == "" {
					break
				}
				if i == 0 {
					if v.Type == nil || syntax(v.Type) != "Outcome" || len(v.Values) != 1 || syntax(v.Values[0]) != "iota" {
						break
					}
				} else if v.Type != nil || len(v.Values) != 0 {
					break
				}
				seen[v.Names[0].Name] = true
			}
			distinct = distinct || len(seen) == len(labels)
		}
	}
	return unsignedByte && distinct
}

type goConstants struct {
	types.Info
	intBits int64
	pkg     *types.Package
}

func targetConstants(ctx context.Context, fset *token.FileSet, files []*ast.File, closed bool) (string, *goConstants, error) {
	cmd := process.Command(ctx, "go", "env", "GOARCH")
	cmd.Env = append(cmd.Environ(), "GOTOOLCHAIN=local")
	data, err := cmd.Output()
	if err != nil {
		return "", nil, fmt.Errorf("go env GOARCH: %w", process.WithContextError(ctx, err))
	}
	arch := strings.TrimSpace(string(data))
	sizes := types.SizesFor("gc", arch)
	if sizes == nil {
		return "", nil, fmt.Errorf("unknown Go gc architecture %q", arch)
	}
	// Inputs may omit unrelated package declarations. Only use constants
	// resolved at the matched operands in the supplied files.
	var constants goConstants
	constants.intBits = sizes.Sizeof(types.Typ[types.Int]) * 8
	constants.Types = make(map[ast.Expr]types.TypeAndValue)
	constants.Uses = make(map[*ast.Ident]types.Object)
	config := types.Config{GoVersion: "go1.27", Sizes: sizes, Error: func(error) {}}
	constants.pkg, err = config.Check(files[0].Name.Name, fset, files, &constants.Info)
	if closed && err != nil {
		return "", nil, fmt.Errorf("check receipt source: %w", err)
	}
	return arch, &constants, nil
}

func (values *goConstants) unsigned(expr ast.Expr) (uint64, error) {
	if value := values.Types[expr].Value; value != nil && value.Kind() == constant.Int {
		if n, ok := constant.Uint64Val(value); ok {
			return n, nil
		}
	}
	return 0, fmt.Errorf("expected an unsigned 64-bit integer constant, got %q", syntax(expr))
}

func widths(file *ast.File, constants *goConstants) (string, error) {
	if file.Name.Name != "zqic" {
		return "", fmt.Errorf("expected package zqic")
	}
	body, err := routine(file, "VarintLen", "func(v uint64) int")
	if err != nil {
		return "", err
	}
	if len(body.List) != 1 {
		return "", fmt.Errorf("expected one VarintLen switch")
	}
	sw, ok := body.List[0].(*ast.SwitchStmt)
	if !ok || sw.Init != nil || sw.Tag != nil {
		return "", fmt.Errorf("expected a condition switch")
	}
	var expr strings.Builder
	hasDefault := false
	for i, item := range sw.Body.List {
		arm := item.(*ast.CaseClause)
		result, _ := returned(arm.Body)
		n, err := strconv.ParseInt(result, 0, 32)
		if err != nil {
			return "", fmt.Errorf("expected a literal width result")
		}
		if arm.List == nil && i == len(sw.Body.List)-1 {
			fmt.Fprintf(&expr, "%d\n", n)
			hasDefault = true
			continue
		}
		if len(arm.List) != 1 {
			return "", fmt.Errorf("expected a single upper bound")
		}
		test, ok := arm.List[0].(*ast.BinaryExpr)
		if !ok || test.Op != token.LEQ || syntax(test.X) != "v" {
			return "", fmt.Errorf("expected v <= an integer threshold")
		}
		bound, err := constants.unsigned(test.Y)
		if err != nil {
			return "", err
		}
		fmt.Fprintf(&expr, "if n ≤ %d then %d else\n  ", bound, n)
	}
	if !hasDefault {
		return "", fmt.Errorf("expected a final default width")
	}
	return "open Koto.Protocol.QUIC\ndef extracted (n : Nat) : Int :=\n  " + expr.String() + `theorem source_refines (v : UInt64) :
    extracted v.toNat = ((choose v.toNat).map (fun w => (w.bytes : Int))).getD (-1) := by
  unfold extracted choose
  split <;> repeat' split
  all_goals simp_all [Width.bytes] <;> omega
#koto_audit source_refines
`, nil
}
