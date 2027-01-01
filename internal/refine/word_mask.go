// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	_ "embed"
	"fmt"
	"go/ast"
	"go/token"
	"strconv"
	"strings"
)

//go:embed word_mask.lean.txt
var wordMaskProof string

// A whole word spans two key periods. The provider rotates the key once
// at entry and resumes byte indexing after the last complete word.
func wordMask(file *ast.File, constants *goBindings) (string, error) {
	var endian, rotate bool
	for _, imp := range file.Imports {
		if imp.Name == nil {
			switch imp.Path.Value {
			case `"encoding/binary"`:
				endian = true
			case `"math/bits"`:
				rotate = true
			}
		}
	}
	if !endian || !rotate {
		return "", fmt.Errorf("word masking requires encoding/binary and math/bits")
	}
	body, err := constants.routine(file, "maskBytes", "func(dst, src []byte, key [4]byte, offset uint64)")
	if err != nil {
		return "", err
	}
	s := body.List
	if len(s) != 4 || syntax(s[0]) != "dst = dst[:len(src)]" || syntax(s[1]) != "i := 0" {
		return "", fmt.Errorf("expected maskBytes to bound the destination and start at byte zero")
	}
	test, group, err := guarded(s[2])
	if err != nil || syntax(test) != "len(src) >= 8" || len(group) != 3 {
		return "", fmt.Errorf("expected a complete word before the first 64-bit load")
	}
	// Extract the actual phase mask before matching the remaining operations.
	var phase ast.Expr
	ast.Inspect(group[0], func(n ast.Node) bool {
		if op, ok := n.(*ast.BinaryExpr); ok && op.Op == token.AND && syntax(op.X) == "offset" {
			phase, op.Y = op.Y, ast.NewIdent("phaseMask")
		}
		return true
	})
	if phase == nil || syntax(group[0]) != "k := bits.RotateLeft32(binary.LittleEndian.Uint32(key[:]), -8*int(offset&phaseMask))" ||
		syntax(group[1]) != "mask := uint64(k)<<32 | uint64(k)" {
		return "", fmt.Errorf("expected a rotated little-endian key in both halves of the word")
	}
	mask, err := constants.unsigned(phase)
	if err != nil {
		return "", err
	}
	loop := func(stmt ast.Stmt, cond, post, store string) bool {
		f, ok := stmt.(*ast.ForStmt)
		return ok && f.Init == nil && f.Cond != nil && f.Post != nil && syntax(f.Cond) == cond &&
			syntax(f.Post) == post && len(f.Body.List) == 1 && syntax(f.Body.List[0]) == store
	}
	if !loop(group[2], "i <= len(src)-8", "i += 8", "binary.LittleEndian.PutUint64(dst[i:], binary.LittleEndian.Uint64(src[i:])^mask)") ||
		!loop(s[3], "i < len(src)", "i++", "dst[i] = src[i] ^ key[(offset+uint64(i))&3]") {
		return "", fmt.Errorf("expected successive little-endian words followed by the remaining bytes")
	}
	if err := constants.predeclared(body); err != nil {
		return "", err
	}
	return strings.Replace(wordMaskProof, "PHASE_MASK", strconv.FormatUint(mask, 10), 1), nil
}
