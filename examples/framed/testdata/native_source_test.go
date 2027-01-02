// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Recover which array each operation selects and when the host waits
// before Return. The digest covers the other statements in these methods,
// including the store after TrySend and the checks after Return.
type nativeReceipt struct {
	send, retry, release, wait string
}

func ownerReceipt(src []byte, provider string) (nativeReceipt, error) {
	var p nativeReceipt
	file, err := parser.ParseFile(token.NewFileSet(), "table.go", src, parser.SkipObjectResolution)
	if err != nil {
		return p, err
	}
	var shape strings.Builder
	bound := false
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			for _, spec := range d.Specs {
				switch s := spec.(type) {
				case *ast.TypeSpec:
					switch s.Name.Name {
					case "provider":
						if bound || !s.Assign.IsValid() || syntax(s.Type) != "urex."+provider {
							return p, fmt.Errorf("expected %s binding", provider)
						}
						bound = true
					case "owner", "worker", "pollReport", "answer", "publication", "output":
						fmt.Fprintln(&shape, syntax(s))
					}
				case *ast.ValueSpec:
					if len(s.Names) == 1 && s.Names[0].Name == "width" {
						fmt.Fprintln(&shape, syntax(d))
					}
				}
			}
		case *ast.FuncDecl:
			if d.Recv == nil {
				continue
			}
			var which *string
			switch syntax(d.Recv.List[0].Type) + "." + d.Name.Name {
			case "*owner.send":
				which = &p.send
			case "*worker.lost":
				which = &p.retry
			case "*owner.release":
				which = &p.release
			case "*owner.publish", "*owner.borrow", "answer.Step", "answer.Observe", "*worker.drive", "*worker.move",
				"*worker.step", "*owner.attach", "*owner.settle", "*owner.shutdown":
			case "*output.settle":
				p.wait, err = settlementGuard(d)
				if err != nil {
					return p, err
				}
			default:
				continue
			}
			if which != nil {
				ast.Inspect(d.Body, func(n ast.Node) bool {
					if x, ok := n.(*ast.IndexExpr); ok && *which == "" {
						switch syntax(x.X) {
						case "h.original":
							*which = "false"
						case "h.retry":
							*which = "true"
						default:
							return true
						}
						x.X = ast.NewIdent("bank")
						return false
					}
					return true
				})
				if *which == "" {
					return p, fmt.Errorf("missing receipt array in %s", d.Name)
				}
			}
			fmt.Fprintln(&shape, syntax(d))
		}
	}
	if !bound {
		return p, fmt.Errorf("missing provider binding")
	}
	const expected = "916067bb071598170e8033df03b6194bfebb8b40fe4f9efcb6d33714acbb62bb"
	if sum := fmt.Sprintf("%x", sha256.Sum256([]byte(shape.String()))); sum != expected {
		return p, fmt.Errorf("unsupported generated receipt control flow (normalized SHA-256 %s)", sum)
	}
	return p, nil
}

func settlementGuard(d *ast.FuncDecl) (string, error) {
	if d.Body == nil || len(d.Body.List) < 3 {
		return "", fmt.Errorf("missing settlement guard")
	}
	wait, ok := d.Body.List[2].(*ast.IfStmt)
	if !ok {
		return "", fmt.Errorf("missing settlement branch")
	}
	// Use the provider's guard parser with the host's local name.
	var bad bool
	ast.Inspect(wait.Cond, func(n ast.Node) bool {
		if field, ok := n.(*ast.SelectorExpr); ok {
			if syntax(field.X) != "r" {
				bad = true
			}
			field.X = &ast.SelectorExpr{X: ast.NewIdent("x"), Sel: ast.NewIdent("result")}
			return false
		}
		return true
	})
	guard, err := receiptGuard(wait.Cond)
	if bad || err != nil {
		return "", fmt.Errorf("unsupported settlement guard")
	}
	wait.Cond = ast.NewIdent("guard")
	return guard, nil
}

func streamForwarding(t *testing.T) {
	t.Helper()
	// ByteStream has its own receive path. Its output methods forward
	// the same endpoint, size and sealed record to the checked Framed store.
	path := filepath.Join(os.Getenv("KOTO_RECEIPT_SOURCE"), "byte_stream.go")
	provider, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	decls := make(map[string]ast.Node)
	if err := receiptDeclarations(decls, provider); err != nil {
		t.Fatal(err)
	}
	for name, want := range map[string]string{
		"*ByteStream.Borrow":  "return s.storage.Borrow(e, size)",
		"*ByteStream.TrySend": "return s.storage.TrySend(e, r)",
	} {
		d, ok := decls[name].(*ast.FuncDecl)
		if !ok || d.Body == nil || len(d.Body.List) != 1 || syntax(d.Body.List[0]) != want {
			t.Fatalf("unexpected stream forwarding in %s", name)
		}
	}
}

func TestKotoReceiptOwner(t *testing.T) {
	code, err := os.ReadFile(os.Getenv("KOTO_TABLE"))
	if err != nil {
		t.Fatal(err)
	}
	streamForwarding(t)
	p, err := ownerReceipt(code, "Framed")
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct{ path, provider string }{
		{"KOTO_STREAM", "ByteStream"}, {"KOTO_SERVICE", "Framed"}, {"KOTO_BYTE", "ByteStream"},
	} {
		src, err := os.ReadFile(os.Getenv(test.path))
		if err != nil {
			t.Fatal(err)
		}
		if other, err := ownerReceipt(src, test.provider); err != nil || other != p {
			t.Fatalf("%s receipt control differs: %+v %v", test.path, other, err)
		}
	}
	model := fmt.Sprintf(`import Urex.Receipt
namespace Koto.Framed.Table
def sendBank : Bool := %s
def retryBank : Bool := %s
def releaseBank : Bool := %s
def waitFor : Urex.Receipt.Guard := %s
end Koto.Framed.Table
`, p.send, p.retry, p.release, p.wait)
	if err := os.WriteFile(os.Getenv("KOTO_TABLE_MODEL"), []byte(model), 0600); err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		old, replacement string
		extracted        bool
	}{
		{"&h.retry[index]", "&h.original[index]", true},
		{"h.original[index].settle()", "h.retry[index].settle()", true},
		{"!r.Done || !r.Released", "!r.Done", true},
		{"out.sealed, out.receipt =", "out.sealed, _ =", false},
		{"if out.sent {", "if false {", false},
		{"if h.original[index].sent {", "if false {", false},
		{"h.issued[out.sealed]; used", "h.issued[out.sealed]; !used", false},
		{"h.issued[out.sealed] = struct{}{}", "delete(h.issued, out.sealed)", false},
		{"out.sent = true", "out.sent = false", false},
		{"&h.original[i], &h.retry[i]", "&h.original[i], &h.original[i]", false},
		{"o.receipt = urex.Receipt{}", "o.receipt = o.receipt", false},
		{"r.Written != width", "r.Written > width", false},
		{"next.last = w.last", "next.last = pollReport{}", false},
		{"n == w.last.Number", "n < w.last.Number", false},
		{"n-1 != w.last.Number", "n-1 < w.last.Number", false},
		{"w.host != keep", "w.host == keep", false},
		{"type provider = urex.Framed", "type provider = urex.ByteStream", false},
	} {
		changed := strings.Replace(string(code), test.old, test.replacement, 1)
		got, err := ownerReceipt([]byte(changed), "Framed")
		if (err == nil) != test.extracted || (err == nil && got == p) {
			t.Errorf("mutation %q: got %+v, %v", test.replacement, got, err)
		}
	}
}
