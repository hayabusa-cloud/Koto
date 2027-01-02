// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// Check the rest of the host with the destination replaced by a blank.
// This binds the refusal paths, the successful TrySend, CloseOutput and
// ReleasePayload together. Comments and formatting do not enter the digest.
func storedReceipt(host *ast.File) (string, error) {
	for _, decl := range host.Decls {
		f, ok := decl.(*ast.FuncDecl)
		if !ok || f.Recv == nil || syntax(f.Recv.List[0].Type) != "*Host" || f.Name.Name != "SendBool" || f.Body == nil {
			continue
		}
		store, err := receiveSite(f, func(a *ast.AssignStmt) bool {
			return a.Tok == token.ASSIGN && len(a.Lhs) == 1 && len(a.Rhs) == 1 && syntax(a.Rhs[0]) == "receipt"
		})
		if err != nil {
			return "", err
		}
		var saved string
		switch syntax(store.Lhs[0]) {
		case "h.receipt":
			saved = "_submitted"
		case "_":
			saved = "_previous"
		default:
			return "", fmt.Errorf("unrecognized receipt destination %s", syntax(store.Lhs[0]))
		}
		store.Lhs[0] = ast.NewIdent("_")
		const expected = "29e49a711a537e419fa45a58a0f129b3031e84eb2fc285cf05318fda7d69fde0"
		if digest := fmt.Sprintf("%x", sha256.Sum256([]byte(syntax(host)))); digest != expected {
			return "", fmt.Errorf("unsupported receipt control flow (normalized SHA-256 %s)", digest)
		}
		return saved, nil
	}
	return "", fmt.Errorf("missing (*Host).SendBool")
}

func submittedPhase(root string) (string, error) {
	native, err := parser.ParseFile(token.NewFileSet(), filepath.Join(root, "native.go"), nil, parser.SkipObjectResolution)
	if err != nil {
		return "", err
	}
	decls := make(map[string]ast.Node)
	if err := receiptDeclarations(decls, native); err != nil {
		return "", err
	}
	send, ok := decls["*Framed.TrySend"].(*ast.FuncDecl)
	if !ok || send.Body == nil {
		return "", fmt.Errorf("missing (*Framed).TrySend")
	}
	lookup, err := receiveCall(send, "d.lookup", 1)
	if err != nil {
		return "", err
	}
	return receiptPhase(lookup.Args[0])
}

// The receipt proof reads the same host bytes as the verified compiler artifact.
func selectedHost(path string) ([]byte, error) {
	src, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	b, err := os.ReadFile(filepath.Join(filepath.Dir(path), "send_koto.go.json"))
	if err != nil {
		return nil, err
	}
	var evidence struct {
		Host struct {
			Files map[string]string `json:"source_sha256"`
		} `json:"host_typing"`
	}
	if err := json.Unmarshal(b, &evidence); err != nil {
		return nil, err
	}
	if len(evidence.Host.Files) != 1 || evidence.Host.Files["host.go"] != fmt.Sprintf("%x", sha256.Sum256(src)) {
		return nil, fmt.Errorf("host.go must be the same single host input selected by koto check -target")
	}
	return src, nil
}

// Both recognizers read Go's selected files, including overlays. Take their
// expected hashes independently from the release that supplied the verifier.
func providerHashes(release string) (map[string]string, error) {
	hashes := make(map[string]string)
	for _, name := range slices.Concat(receiptFiles, framedFiles) {
		key := "urex/" + name
		if _, ok := hashes[key]; ok {
			continue
		}
		b, err := os.ReadFile(filepath.Join(release, name))
		if err != nil {
			return nil, err
		}
		hashes[key] = fmt.Sprintf("%x", sha256.Sum256(b))
	}
	return hashes, nil
}

func receiptProvider(selected, release string) (receiptProgram, error) {
	hashes, err := providerHashes(release)
	if err != nil {
		return receiptProgram{}, err
	}
	if _, err := framedSource(selected, hashes); err != nil {
		return receiptProgram{}, err
	}
	return receiptSource(selected, hashes)
}

// Commit and TrySend must refer to the same Draft incarnation. The receipt
// recognizer extracts the phase, guard, reclaim and debit operations.
func TestKotoReceipt(t *testing.T) {
	path := os.Getenv("KOTO_RECEIPT_HOST")
	src, err := selectedHost(path)
	if err != nil {
		t.Fatal(err)
	}
	host, err := parser.ParseFile(token.NewFileSet(), path, src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	saved, err := storedReceipt(host)
	if err != nil {
		t.Fatal(err)
	}
	root := os.Getenv("KOTO_RECEIPT_SOURCE")
	p, err := receiptProvider(root, os.Getenv("KOTO_UREX_RELEASE"))
	if err != nil {
		t.Fatal(err)
	}
	phase, err := submittedPhase(root)
	if err != nil {
		t.Fatal(err)
	}
	model := fmt.Sprintf(`import Urex.Reservation
namespace Koto.Framed
open Urex.Receipt
def program : Program := ⟨%s, %s, %s, %t⟩
def debit : Ledger.Debit := %s
def receiptAfter (_previous : Handle) : Option Handle → Handle
  | none => _previous
  | some _submitted => %s
def phaseAtSend : Phase := %s
def rejectRecord (_generation _phase : Bool) : Bool := %s
theorem certified : Certified program := by
  intro ph d r
  cases ph <;> cases d <;> cases r <;> decide
end Koto.Framed
`, p.observeFrom, p.returnPhase, p.refusal, p.reclaim, p.debit, saved, phase, p.recordReject)
	if err := os.WriteFile(os.Getenv("KOTO_RECEIPT_MODEL"), []byte(model), 0600); err != nil {
		t.Fatal(err)
	}
}

func TestKotoReceiptProviderMismatch(t *testing.T) {
	// operation.go belongs only to the framed recognizer. Keep its syntax
	// unchanged so that only the comparison with the release can reject it.
	selected := t.TempDir()
	if err := os.CopyFS(selected, os.DirFS(os.Getenv("KOTO_RECEIPT_SOURCE"))); err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(selected, "operation.go")
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, append(b, '\n'), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := receiptProvider(selected, os.Getenv("KOTO_UREX_RELEASE")); err == nil || !strings.Contains(err.Error(), "operation.go") {
		t.Fatalf("expected a release mismatch for operation.go, got %v", err)
	}
}

func TestKotoReceiptPaths(t *testing.T) {
	host, err := parser.ParseFile(token.NewFileSet(), os.Getenv("KOTO_RECEIPT_HOST"), nil, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	base := strings.Replace(syntax(host), "h.receipt = receipt", "_ = receipt", 1)
	for _, tc := range []struct{ name, before, after, want string }{
		{"save on success", "_ = receipt", "h.receipt = receipt", "_submitted"},
		{"discard on success", "_ = receipt", "_ = receipt", "_previous"},
		{"forget identity", "h.issued[record] = struct{}{}", "delete(h.issued, record)", ""},
		{"reverse admission", "h.issued[record]; used", "h.issued[record]; !used", ""},
		{"clear on refusal", "_ = record.Return()", "h.receipt = urex.Receipt{}\n_ = record.Return()", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if !strings.Contains(base, tc.before) {
				t.Fatalf("missing control statement %q", tc.before)
			}
			changed := strings.Replace(base, tc.before, tc.after, 1)
			host, err := parser.ParseFile(token.NewFileSet(), "host.go", changed, parser.SkipObjectResolution)
			if err != nil {
				t.Fatal(err)
			}
			got, err := storedReceipt(host)
			if got != tc.want || (err != nil) != (tc.want == "") {
				t.Fatalf("stored receipt = %q, error = %v", got, err)
			}
		})
	}
}
