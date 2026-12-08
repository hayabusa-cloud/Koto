// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"fmt"
	"slices"
	"strings"
)

// Eval identifies the submitted backing at the issuer's actual delivery state.
func (e IssuerEntry) Eval(delivered func(string) bool) string {
	n := e.root
	for n.site != "" {
		if delivered(n.site) {
			n = n.yes
		} else {
			n = n.no
		}
	}
	return n.out
}

func included(xs, ys []string) bool {
	for _, x := range xs {
		if !slices.Contains(ys, x) {
			return false
		}
	}
	return true
}

func (e *IssuerEntry) derive() error {
	// Repeated tests consult the same delivery state throughout the call.
	// Negative tests disappear from a route only after consistency is known.
	var loans [][]string
	var independent []string
	seen := map[string]bool{}
	var visit func(*decision, []string) error
	visit = func(n *decision, present []string) error {
		if n == nil {
			return fmt.Errorf("issuer can fall through without returning")
		}
		if n.site == "" {
			switch n.out {
			case "borrow":
				loans = append(loans, append([]string{}, present...))
			case "separate":
				independent = append([]string{}, present...)
			}
			return nil
		}
		if grant, known := seen[n.site]; known {
			if grant {
				return visit(n.yes, present)
			}
			return visit(n.no, present)
		}
		seen[n.site] = true
		if err := visit(n.yes, append(present, n.site)); err != nil {
			return err
		}
		seen[n.site] = false
		err := visit(n.no, present)
		delete(seen, n.site)
		return err
	}
	if err := visit(e.root, nil); err != nil {
		return err
	}
	if len(loans) != 0 && independent != nil {
		return fmt.Errorf("one entry can submit both backings: delivered %q borrows, delivered %q submits separate storage", loans[0], independent)
	}
	e.Separate = independent != nil
	for _, r := range slices.Backward(loans) {
		if slices.ContainsFunc(e.Routes, func(s []string) bool { return included(s, r) }) {
			continue
		}
		e.Routes = slices.DeleteFunc(e.Routes, func(s []string) bool { return included(r, s) })
		e.Routes = append([][]string{r}, e.Routes...)
	}
	return nil
}

// WriteCode preserves shared continuations in the certificate. Only numeric
// site indices and the three closed return constructors enter Lean source.
func (e IssuerEntry) WriteCode(b *strings.Builder, index int, sites map[string]int) {
	fmt.Fprintf(b, "def issuer%d : Issuer.Code :=\n", index)
	nodes := make(map[*decision]int)
	var emit func(*decision) int
	emit = func(n *decision) int {
		if i, ok := nodes[n]; ok {
			return i
		}
		expr := ".ret ." + n.out
		if n.site != "" {
			yes, no := emit(n.yes), emit(n.no)
			expr = fmt.Sprintf(".test %d n%d n%d", sites[n.site], yes, no)
		}
		i := len(nodes)
		nodes[n] = i
		fmt.Fprintf(b, "  let n%d : Issuer.Code := %s\n", i, expr)
		return i
	}
	root := emit(e.root)
	fmt.Fprintf(b, "  n%d\n", root)
}
