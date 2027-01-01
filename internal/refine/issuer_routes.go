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

// compact projects a closed decision for route extraction only. A read in
// one arm can disappear and expose a common successor at the parent.
// Keep the original decision for delivery replay and the certificate.
func (p *issuerParser) compact(root *decision) *decision {
	// Without a shared successor no test can be the first one removed.
	if !p.shared {
		return root
	}
	memo := make(map[*decision]*decision)
	var visit func(*decision) *decision
	visit = func(d *decision) *decision {
		if d == nil || d.site == "" {
			return d
		}
		if v, ok := memo[d]; ok {
			return v
		}
		yes, no := visit(d.yes), visit(d.no)
		v := d
		if p.sameDecision(yes, no) {
			v = no
		} else if yes != d.yes || no != d.no {
			v = &decision{site: d.site, yes: yes, no: no}
		}
		memo[d] = v
		return v
	}
	return visit(root)
}

func (e *IssuerEntry) derive(root *decision) error {
	// Each path tests a site at most once, so all its answers can coexist.
	// Only positive answers are required in the issued inventory.
	var loans [][]string
	var independent []string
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
		if err := visit(n.yes, append(present, n.site)); err != nil {
			return err
		}
		return visit(n.no, present)
	}
	if err := visit(root, nil); err != nil {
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

// WriteCode keeps the original tests and certifies the compact decision
// used by the admission and exclusion checkers.
func (e IssuerEntry) WriteCode(b *strings.Builder, index int, sites map[string]int) {
	name := fmt.Sprintf("issuer%d", index)
	fmt.Fprintf(b, "def %sSource : Issuer.SharedCode :=\n", name)
	nodes := make(map[*decision]int)
	var emit func(*decision) int
	emit = func(n *decision) int {
		if i, ok := nodes[n]; ok {
			return i
		}
		expr := ".ret ." + n.out
		if n.site != "" {
			if n.yes == n.no {
				expr = fmt.Sprintf(".shared %d n%d", sites[n.site], emit(n.no))
			} else {
				expr = fmt.Sprintf(".test %d n%d n%d", sites[n.site], emit(n.yes), emit(n.no))
			}
		}
		i := len(nodes)
		nodes[n] = i
		fmt.Fprintf(b, "  let n%d : Issuer.SharedCode := %s\n", i, expr)
		return i
	}
	root := emit(e.root)
	fmt.Fprintf(b, "  n%d\n", root)
	fmt.Fprintf(b, `def %[1]s : Issuer.Code := %[1]sSource.compact
theorem %[1]s_eval (d : Issuer.Grants) : %[1]s.eval d = %[1]sSource.expand.eval d :=
  %[1]sSource.eval_compact d
theorem %[1]s_basis (out : Issuer.Sink) : %[1]s.basis out = %[1]sSource.expand.basis out :=
  %[1]sSource.basis_compact (%[1]sSource.fresh_expand [] rfl) out
`, name)
}
