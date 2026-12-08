// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// Issuer contains all submission entrypoints in a selected Go file. Each entry
// reads the delivered permissions for the full request key passed to that call.
type Issuer struct {
	Resource string
	Entries  []IssuerEntry
	Sites    []string
	Digest   [32]byte
}

type IssuerEntry struct {
	Name     string
	Routes   [][]string
	Separate bool
	root     *decision
}

type decision struct {
	site    string
	out     string
	yes, no *decision
}

type issuerImports map[string]*types.Package

func (m issuerImports) Import(path string) (*types.Package, error) {
	if p := m[path]; p != nil {
		return p, nil
	}
	return nil, fmt.Errorf("unknown issuer import %q", path)
}

// Type-check identifiers, scopes and operands offline. These declarations
// describe exactly the calls admitted below; the host builds the same source
// against its real urex, takt and iox revisions.
func issuerTypes(file *ast.File, fset *token.FileSet) (*types.Info, error) {
	pkgs := issuerImports{}
	cfg := types.Config{Importer: pkgs, GoVersion: "go1.27"}
	for _, src := range []string{
		"package takt; type Token uint64",
		"package iox; var ErrWouldBlock error",
		`package urex; import "code.hybscloud.com/takt"; type Backend struct{}; type WriteOp struct{ FD int32; Offset int64; Buf []byte }; func (*Backend) Submit(WriteOp) (takt.Token,error)`,
	} {
		f, err := parser.ParseFile(fset, "", src, 0)
		if err != nil {
			return nil, err
		}
		path := "code.hybscloud.com/" + f.Name.Name
		pkgs[path], err = cfg.Check(path, fset, []*ast.File{f}, nil)
		if err != nil {
			return nil, err
		}
	}
	info := &types.Info{Uses: map[*ast.Ident]types.Object{}, Defs: map[*ast.Ident]types.Object{}}
	_, err := cfg.Check(file.Name.Name, fset, []*ast.File{file}, info)
	return info, err
}

func ReadIssuer(src Source) (*Issuer, error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, src.Path, src.Data, parser.ParseComments)
	if err != nil {
		return nil, err
	}
	for _, group := range file.Comments {
		for _, comment := range group.List {
			if strings.HasPrefix(comment.Text, "//go:") {
				return nil, fmt.Errorf("issuer file contains a Go directive")
			}
		}
	}
	info, err := issuerTypes(file, fset)
	if err != nil {
		return nil, err
	}
	var key string
	var funcs []*ast.FuncDecl
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			if d.Tok == token.IMPORT {
				for _, s := range d.Specs {
					if s.(*ast.ImportSpec).Name != nil {
						return nil, fmt.Errorf("issuer requires the canonical runtime package names")
					}
				}
				continue
			}
			if d.Tok != token.TYPE || len(d.Specs) != 1 || key != "" {
				return nil, fmt.Errorf("issuer file requires one request key type and submission functions")
			}
			t := d.Specs[0].(*ast.TypeSpec)
			st, ok := info.Defs[t.Name].Type().Underlying().(*types.Struct)
			if !ok || t.Assign.IsValid() || t.TypeParams != nil || st.NumFields() != 2 ||
				st.Field(0).Name() != "Token" || st.Field(1).Name() != "Generation" ||
				st.Field(0).Type() != types.Typ[types.Uint64] || st.Field(1).Type() != types.Typ[types.Uint64] {
				return nil, fmt.Errorf("request key needs Token and Generation of type uint64")
			}
			key = t.Name.Name
		case *ast.FuncDecl:
			funcs = append(funcs, d)
		}
	}
	if key == "" || len(funcs) == 0 {
		return nil, fmt.Errorf("issuer file requires a request key type and at least one entry")
	}
	result := Issuer{Digest: sha256.Sum256(src.Data)}
	for _, f := range funcs {
		p := issuerParser{info: info, aliases: map[types.Object]ast.Expr{}, sites: &result.Sites}
		entry, resource, err := p.entry(f, key)
		if err != nil {
			return nil, fmt.Errorf("issuer %s: %w", f.Name, err)
		}
		if result.Resource != "" && result.Resource != resource {
			return nil, fmt.Errorf("issuer entries must name the same protected resource")
		}
		result.Resource = resource
		result.Entries = append(result.Entries, entry)
	}
	slices.Sort(result.Sites)
	result.Sites = slices.Compact(result.Sites)
	return &result, nil
}

type issuerParser struct {
	info                                      *types.Info
	aliases                                   map[types.Object]ast.Expr
	sites                                     *[]string
	backend, storage, grants, key, fd, offset types.Object
}

func (p *issuerParser) object(e ast.Expr) types.Object {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		return p.info.Uses[id]
	}
	return nil
}

func (p *issuerParser) entry(f *ast.FuncDecl, key string) (IssuerEntry, string, error) {
	var entry IssuerEntry
	if f.Recv != nil || f.Type.TypeParams != nil || f.Body == nil || f.Type.Results == nil || len(f.Type.Results.List) != 3 ||
		syntax(f.Type.Results.List[0].Type) != "takt.Token" ||
		syntax(f.Type.Results.List[1].Type) != "[]byte" || syntax(f.Type.Results.List[2].Type) != "error" {
		return entry, "", fmt.Errorf("expected a function returning (takt.Token, []byte, error)")
	}
	parameters := []string{"*urex.Backend", "[]byte", "map[string]map[" + key + "]bool", key, "int32", "int64"}
	var args []types.Object
	for _, field := range f.Type.Params.List {
		for _, name := range field.Names {
			if len(args) >= len(parameters) || syntax(field.Type) != parameters[len(args)] || name.Name == "_" {
				return entry, "", fmt.Errorf("unsupported parameter %s %s", name, syntax(field.Type))
			}
			args = append(args, p.info.Defs[name])
		}
	}
	if len(args) != len(parameters) {
		return entry, "", fmt.Errorf("expected backend, protected slice, grants, key, descriptor and offset")
	}
	p.backend, p.storage, p.grants, p.key, p.fd, p.offset = args[0], args[1], args[2], args[3], args[4], args[5]
	// Resolve only local, immutable aliases. Go's type checker supplies lexical
	// identity even when an inner block shadows a name.
	ast.Inspect(f.Body, func(n ast.Node) bool {
		if a, ok := n.(*ast.AssignStmt); ok && a.Tok == token.DEFINE && len(a.Lhs) == 1 && len(a.Rhs) == 1 {
			if id, ok := a.Lhs[0].(*ast.Ident); ok {
				p.aliases[p.info.Defs[id]] = a.Rhs[0]
			}
		}
		return true
	})
	root, err := p.block(f.Body.List, nil)
	if err != nil {
		return entry, "", err
	}
	entry = IssuerEntry{Name: f.Name.Name, root: root}
	if err := entry.derive(); err != nil {
		return entry, "", err
	}
	return entry, p.storage.Name(), nil
}

func (p *issuerParser) buffer(e ast.Expr) (string, bool) {
	if p.object(e) == p.storage {
		return "borrow", true
	}
	if alias := p.aliases[p.object(e)]; alias != nil {
		return p.buffer(alias)
	}
	lit, ok := ast.Unparen(e).(*ast.CompositeLit)
	if !ok || syntax(lit.Type) != "[]byte" || len(lit.Elts) == 0 {
		return "", false
	}
	for _, e := range lit.Elts {
		n, ok := e.(*ast.BasicLit)
		if !ok || n.Kind != token.INT {
			return "", false
		}
	}
	return "separate", true
}

func (p *issuerParser) test(e ast.Expr, yes, no *decision) (*decision, error) {
	e = ast.Unparen(e)
	if alias := p.aliases[p.object(e)]; alias != nil {
		return p.test(alias, yes, no)
	}
	switch x := e.(type) {
	case *ast.Ident:
		switch p.object(x) {
		case types.Universe.Lookup("true"):
			return yes, nil
		case types.Universe.Lookup("false"):
			return no, nil
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			return p.test(x.X, no, yes)
		}
	case *ast.BinaryExpr:
		right, err := p.test(x.Y, yes, no)
		if err != nil {
			return nil, err
		}
		switch x.Op {
		case token.LAND:
			return p.test(x.X, right, no)
		case token.LOR:
			return p.test(x.X, yes, right)
		}
	case *ast.IndexExpr:
		row, ok := ast.Unparen(x.X).(*ast.IndexExpr)
		if ok && p.object(row.X) == p.grants && p.object(x.Index) == p.key {
			if lit, ok := ast.Unparen(row.Index).(*ast.BasicLit); ok && lit.Kind == token.STRING {
				name, err := strconv.Unquote(lit.Value)
				if err == nil && name != "" {
					*p.sites = append(*p.sites, name)
					return &decision{site: name, yes: yes, no: no}, nil
				}
			}
		}
	}
	return nil, fmt.Errorf("expected a Boolean expression over grants for this key, got %s", syntax(e))
}

func (p *issuerParser) block(stmts []ast.Stmt, next *decision) (*decision, error) {
	for i := len(stmts) - 1; i >= 0; i-- {
		var err error
		switch s := stmts[i].(type) {
		case *ast.ReturnStmt:
			if len(s.Results) == 3 && syntax(s.Results[0]) == "0" && p.object(s.Results[1]) == types.Universe.Lookup("nil") && syntax(s.Results[2]) == "iox.ErrWouldBlock" {
				next = &decision{out: "refuse"}
				continue
			}
			if i == 0 {
				return nil, fmt.Errorf("return must immediately follow its native submission")
			}
			next, err = p.submission(stmts[i-1], s)
			i--
		case *ast.IfStmt:
			if s.Init != nil {
				return nil, fmt.Errorf("unsupported initializer on an issuer branch")
			}
			yes, err := p.block(s.Body.List, next)
			if err != nil {
				return nil, err
			}
			other := next
			switch x := s.Else.(type) {
			case nil:
			case *ast.BlockStmt:
				other, err = p.block(x.List, next)
			case *ast.IfStmt:
				other, err = p.block([]ast.Stmt{x}, next)
			}
			if err != nil {
				return nil, err
			}
			next, err = p.test(s.Cond, yes, other)
			if err != nil {
				return nil, err
			}
		case *ast.AssignStmt:
			if len(s.Lhs) != 1 || len(s.Rhs) != 1 || s.Tok != token.DEFINE {
				return nil, fmt.Errorf("expected an immutable alias or a returned submission")
			}
			if _, buffer := p.buffer(s.Rhs[0]); !buffer {
				_, err = p.test(s.Rhs[0], nil, nil)
			}
		default:
			return nil, fmt.Errorf("unsupported statement %s", syntax(s))
		}
		if err != nil {
			return nil, err
		}
	}
	return next, nil
}

func (p *issuerParser) submission(stmt ast.Stmt, ret *ast.ReturnStmt) (*decision, error) {
	fail := fmt.Errorf("expected a direct urex.WriteOp submission followed by return of its token, buffer and error")
	a, ok := stmt.(*ast.AssignStmt)
	if !ok || a.Tok != token.DEFINE || len(a.Lhs) != 2 || len(a.Rhs) != 1 || len(ret.Results) != 3 {
		return nil, fail
	}
	for i, arg := range a.Lhs {
		id, ok := arg.(*ast.Ident)
		if !ok || id.Name == "_" || p.info.Defs[id] == nil || p.info.Defs[id] != p.object(ret.Results[2*i]) {
			return nil, fail
		}
	}
	call, ok := a.Rhs[0].(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return nil, fail
	}
	fn, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || fn.Sel.Name != "Submit" || p.object(fn.X) != p.backend {
		return nil, fail
	}
	op, ok := call.Args[0].(*ast.CompositeLit)
	if !ok || syntax(op.Type) != "urex.WriteOp" || len(op.Elts) != 3 {
		return nil, fail
	}
	fields := map[string]ast.Expr{}
	for _, arg := range op.Elts {
		kv, ok := arg.(*ast.KeyValueExpr)
		if !ok {
			return nil, fail
		}
		fields[syntax(kv.Key)] = kv.Value
	}
	if fields["Buf"] == nil || fields["FD"] == nil || fields["Offset"] == nil ||
		p.object(fields["FD"]) != p.fd || p.object(fields["Offset"]) != p.offset ||
		p.object(fields["Buf"]) == nil || p.object(fields["Buf"]) != p.object(ret.Results[1]) {
		return nil, fail
	}
	out, ok := p.buffer(fields["Buf"])
	if !ok {
		return nil, fmt.Errorf("unsupported backing for the submitted slice")
	}
	return &decision{out: out}, nil
}
