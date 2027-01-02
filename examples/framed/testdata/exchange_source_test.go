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

// Read the guard, the post-TrySend destination and the admission predicate.
// Check the surrounding statements against the reviewed control flow. The
// endpoint certificate checks Step separately for each role.
func exchangeOwner(dir, wire string) (string, error) {
	var shape strings.Builder
	var wait, save, commit string
	for _, name := range []string{"custody/admission.go", "server/server.go", "player/player.go"} {
		f, err := parser.ParseFile(token.NewFileSet(), filepath.Join(dir, wire, name), nil, parser.SkipObjectResolution)
		if err != nil {
			return "", err
		}
		for _, decl := range f.Decls {
			if d, ok := decl.(*ast.FuncDecl); ok && d.Recv != nil {
				switch syntax(d.Recv.List[0].Type) + "." + d.Name.Name {
				case "*machine.Step":
					continue
				case "*output.settle":
					guard, err := settlementGuard(d)
					if err != nil || wait != "" && wait != guard {
						return "", fmt.Errorf("inconsistent settlement guard %q: %v", guard, err)
					}
					wait = guard
				case "*owner.send":
					stored, err := receiveSite(d, func(s *ast.AssignStmt) bool {
						return len(s.Rhs) == 1 && syntax(s.Rhs[0]) == "receipt"
					})
					if err != nil {
						return "", err
					}
					var value string
					switch syntax(stored.Lhs[0]) {
					case "h.out.receipt":
						value = "true"
					case "_":
						value = "false"
					default:
						return "", fmt.Errorf("unknown receipt destination")
					}
					if save != "" && save != value {
						return "", fmt.Errorf("different receipt destinations")
					}
					save = value
					stored.Lhs[0] = ast.NewIdent("_")
				case "*Admissions.Admit":
					for _, stmt := range d.Body.List {
						branch, ok := stmt.(*ast.IfStmt)
						if !ok || !strings.Contains(syntax(branch.Body), "a.issued[q] =") {
							continue
						}
						switch syntax(branch.Cond) {
						case "accepted", "!accepted":
							commit = syntax(branch.Cond)
						default:
							return "", fmt.Errorf("unknown request commit guard")
						}
						branch.Cond = ast.NewIdent("commit")
					}
				}
			}
			fmt.Fprintln(&shape, syntax(decl))
		}
	}
	expect := map[string]string{
		"framed": "33aad980e30aeba876087f98c519916a240f3b93a187e3581e894efb9086b5dd",
		"stream": "143b3f8b136b54af8e2141dea88cb6a76f737733b8d6e405d3faf956736628c8",
	}
	if got := fmt.Sprintf("%x", sha256.Sum256([]byte(shape.String()))); got != expect[wire] {
		return "", fmt.Errorf("unsupported %s exchange owner (normalized SHA-256 %s)", wire, got)
	}
	return fmt.Sprintf(`
namespace Koto.Exchange.Source
def waitFor : Urex.Receipt.Guard := %s
def keepsReceipt : Bool := %s
def commit (accepted : Bool) : Bool := %s
end Koto.Exchange.Source
`, wait, save, commit), nil
}

// Compile the selected codec and read the same Go files as the release's
// translator. Its input hashes come from the independent release snapshot.
func TestKotoExchange(t *testing.T) {
	dir := os.Getenv("KOTO_EXCHANGE_ROOT")
	var first string
	for _, wire := range []string{"framed", "stream"} {
		facts, err := exchangeOwner(dir, wire)
		if err != nil {
			t.Error(err)
			continue
		}
		if first != "" && first != facts {
			t.Fatal("transport changed owner semantics")
		}
		first = facts
	}
	if t.Failed() {
		return
	}
	hashes, err := providerHashes(os.Getenv("KOTO_UREX_RELEASE"))
	if err != nil {
		t.Fatal(err)
	}
	roots := make(map[string]string)
	codec, err := selectedCodec(filepath.Join(dir, "framed", "server"), roots, hashes)
	if err != nil {
		t.Fatal(err)
	}
	root := roots["urex"]
	t.Setenv("KOTO_RECEIPT_SOURCE", root)
	streamForwarding(t)
	p, err := receiptSource(root, hashes)
	if err != nil {
		t.Fatal(err)
	}
	f, err := framedSource(root, hashes)
	if err != nil {
		t.Fatal(err)
	}
	decoder, err := codecSource(codec.data)
	if err != nil {
		t.Fatal(err)
	}
	model := strings.Join(receiptSections(p, f, decoder, codec), "\n")
	if err := os.WriteFile(os.Getenv("KOTO_EXCHANGE_MODEL"), []byte(model+first), 0600); err != nil {
		t.Fatal(err)
	}
}
