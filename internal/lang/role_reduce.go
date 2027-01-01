// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package lang

import (
	"fmt"
	"slices"
	"strings"
)

type reduction struct {
	source        string
	width         int
	before, after []*bitExpr
}

func (r *Role) Reductions() []string {
	var out []string
	for _, red := range r.reductions {
		out = append(out, red.source)
	}
	return out
}

// value emits a closed expression in the nominal source type.
func (t *roleType) value(data []bool) string {
	if len(t.fields) != 0 {
		return t.record(func(field roleField, offset int) string {
			return field.kind.value(data[offset:])
		})
	}
	return t.cases[caseIndex(data[:t.width])]
}

func (t *roleType) record(field func(roleField, int) string) string {
	parts := make([]string, len(t.fields))
	offset := 0
	for i, f := range t.fields {
		parts[i] = field(f, offset)
		offset += f.kind.width
	}
	return t.name + "(" + strings.Join(parts, ", ") + ")"
}

// A column keeps its original slot even when we test a control bit
// before the larger values it selects.
type column struct {
	roleField
	offset int
}

func columns(params []roleField) []column {
	var out []column
	offset := 0
	for _, f := range params {
		f.kind.walkLeaves(f.name, offset, func(leaf roleField, at int) {
			out = append(out, column{leaf, at})
		})
		offset += f.kind.width
	}
	// Split equal-width inputs from the right so a chain of switches
	// reads in declaration order when rebuilt from the inside out.
	slices.Reverse(out)
	slices.SortStableFunc(out, func(a, b column) int { return a.kind.width - b.kind.width })
	return out
}

// Quote a whole enum whenever any of its bits is read. Keeping the
// original offsets lets different outputs use different input fields.
func (v roleValue) dependencies(inputs []column, width int) ([]column, int) {
	if len(inputs) == 0 {
		return nil, 0
	}
	counts := make([]int, width)
	for _, bit := range v.bits {
		bit.countSlots(counts, 1)
	}
	var used []column
	n := 0
	for _, c := range inputs {
		for _, count := range counts[c.offset : c.offset+c.kind.width] {
			if count != 0 {
				used = append(used, c)
				n += c.kind.width
				break
			}
		}
	}
	return used, n
}

// Read each output field independently. Only its inputs vary across rows.
func residual(v roleValue, inputs []column, env []bool) string {
	if len(v.kind.fields) != 0 {
		return v.kind.record(func(f roleField, offset int) string {
			return residual(roleValue{f.kind, v.bits[offset : offset+f.kind.width]}, inputs, env)
		})
	}
	inputs, width := v.dependencies(inputs, len(env))
	rows := make([]int, 1<<width)
	bits := make([]bool, len(v.bits))
	for i := range rows {
		shift := width
		for _, c := range inputs {
			shift -= c.kind.width
			assignment(env[c.offset:c.offset+c.kind.width], i>>shift)
		}
		for j, e := range v.bits {
			bits[j] = e.eval(env)
		}
		rows[i] = caseIndex(bits)
	}
	return quoteCases(v.kind, inputs, rows)
}

// Prefer a literal or an entire field to a case split. In particular,
// selecting a seat does not require listing the possible seat numbers.
func quoteCases(t *roleType, inputs []column, rows []int) string {
	if slices.IndexFunc(rows, func(i int) bool { return i != rows[0] }) < 0 {
		return t.cases[rows[0]]
	}
	stride := len(rows)
	for _, c := range inputs {
		stride /= len(c.kind.cases)
		if c.kind == t && projection(rows, stride, len(t.cases)) {
			return c.name
		}
	}
	c := inputs[0]
	size := len(rows) / len(c.kind.cases)
	branch := func(i int) string { return quoteCases(t, inputs[1:], rows[i*size:(i+1)*size]) }
	if c.kind == roleBool && t == roleBool && opposite(rows[:size], rows[size:]) {
		left := branch(0)
		if left == "true" {
			return "!" + c.name
		}
		// Keep the larger operand on the left. Lowering equality uses
		// the right operand twice for the two possible left bits.
		return "(" + left + " != " + c.name + ")"
	}
	result := branch(len(c.kind.cases) - 1)
	for i := len(c.kind.cases) - 2; i >= 0; i-- {
		choice := branch(i)
		if choice == result {
			continue
		}
		if c.kind == roleBool {
			return "select(" + c.name + ", " + result + ", " + choice + ")"
		}
		result = "select(" + c.name + " == " + c.kind.cases[i] + ", " + choice + ", " + result + ")"
	}
	return result
}

func projection(rows []int, stride, cases int) bool {
	for i, value := range rows {
		if i/stride%cases != value {
			return false
		}
	}
	return true
}

func opposite(a, b []int) bool {
	for i := range a {
		if a[i] == b[i] {
			return false
		}
	}
	return true
}

// Retain the typed source when case splitting would enlarge it. Group
// infix operands explicitly so the result can be read back in isolation.
func (e *roleExpr) source() string {
	switch e.op {
	case "name":
		return e.name
	case "call":
		args := make([]string, len(e.args))
		for i, a := range e.args {
			args[i] = a.source()
		}
		return e.name + "(" + strings.Join(args, ", ") + ")"
	case ".":
		return e.args[0].source() + "." + e.name
	case "!":
		return "!" + e.args[0].source()
	default:
		return "(" + e.args[0].source() + " " + e.op + " " + e.args[1].source() + ")"
	}
}

// Check a proposed expression in a copy of the declaration environment.
// An oversized candidate must not invalidate an admissible source.
func (p roleChecker) readReduction(env roleEnv, expr string) (roleValue, error) {
	parser := roleParser{newParser("reduction", strings.NewReader(expr))}
	e := parser.expr(0)
	if parser.err != nil || parser.text != "" {
		return roleValue{}, fmt.Errorf("cannot read reduced expression %s", expr)
	}
	after := p.expr(env, e)
	return after, p.err
}

func (e *bitExpr) countSlots(counts []int, delta int) {
	switch e.op {
	case "slot":
		counts[e.index] += delta
	case "ite":
		e.test.countSlots(counts, delta)
		e.yes.countSlots(counts, delta)
		e.no.countSlots(counts, delta)
	}
}

// A slot can later supply the whole negation or either of its literals.
func (e *bitExpr) mayNegate() bool {
	return e.op == "slot" || e.op == "ite" &&
		(e.yes.op == "false" || e.yes.op == "slot") &&
		(e.no.op == "true" || e.no.op == "slot")
}

// A caller can balance select(x, y, !y) into select(y, x, !x).
// Either original arm still fits alongside x, but both may not fit.
// Charge one node for the other arm and prefer a statically live arm.
func (e *bitExpr) budget(use func(int)) int {
	switch e.op {
	case "slot":
		use(e.index)
	case "ite":
		n := 1 + e.test.budget(use)
		if !e.no.mayNegate() {
			return n + e.yes.budget(use) + e.no.budget(use)
		}
		if e.test.op == "true" {
			return n + e.yes.budget(use) + 1
		}
		return n + 1 + e.no.budget(use)
	}
	return 1
}

// Each declaration advances only toward its written body.
type comparisonCheck uint8

const (
	countUses comparisonCheck = iota
	sharedArms
	rebuiltArms
	writtenBody
)

func (check comparisonCheck) matches(a, b *bitExpr) bool {
	return a == b || check == rebuiltArms && a.sameTree(b)
}

// Substituting an argument of size n costs n-1 extra nodes at every
// occurrence. Check each output separately, as the expansion limit does.
func (v roleValue) fits(original roleValue, width int, check comparisonCheck) bool {
	if v.kind != original.kind {
		return false
	}
	counts := make([]int, width)
	for i, b := range v.bits {
		src := original.bits[i]
		if b.size > src.size {
			return false
		}
		// Re-reading the rewrite can rebuild both arms. If their trees
		// agree, the same swaps remain available and only the tests differ.
		for check != countUses && b.op == "ite" && src.op == "ite" &&
			check.matches(b.yes, src.yes) && check.matches(b.no, src.no) {
			b, src = b.test, src.test
		}
		clear(counts)
		if check == countUses || b.op == "slot" {
			// Swapping operands keeps at least one copy of every input.
			src.countSlots(counts, 1)
		} else if b.size > src.budget(func(i int) { counts[i]++ }) {
			return false
		}
		b.countSlots(counts, -1)
		for _, remaining := range counts {
			if remaining < 0 {
				return false
			}
		}
	}
	return true
}

// All conditionals for one output bit share the next check and a lower
// bound on the alternative's size after substitution and balancing.
type reductionOrigin struct {
	id      int
	next    comparisonCheck
	minimum int
	slots   []int
}

func (o *reductionOrigin) use(i int) { o.slots = append(o.slots, i) }

// Instantiate the alternative's budget once per output bit at this call.
// Each charged slot already costs one node. Its argument may itself
// mention slots that a later caller will supply, even if the rewrite
// no longer reads that argument.
func (o *reductionOrigin) atCall(args []*bitExpr, origins map[*reductionOrigin]*reductionOrigin) *reductionOrigin {
	if o == nil || len(o.slots) == 0 {
		return o
	}
	if next, ok := origins[o]; ok {
		return next
	}
	next := &reductionOrigin{id: o.id, next: o.next, minimum: o.minimum}
	for _, i := range o.slots {
		next.minimum += args[i].budget(next.use) - 1
		if next.minimum > MaxBranchNodes {
			// The alternative cannot fit, even after balancing.
			next = nil
			break
		}
	}
	origins[o] = next
	return next
}

func (v roleValue) markAlternative(id int, next comparisonCheck, other roleValue) {
	for i, bit := range v.bits {
		if bit.op == "ite" {
			origin := &reductionOrigin{id: id, next: next}
			origin.minimum = other.bits[i].budget(origin.use)
			bit.markReduction(origin)
		}
	}
}

// Restored bodies can call earlier helpers. Keep their labels intact.
func (e *bitExpr) markReduction(origin *reductionOrigin) {
	if e.op == "ite" && e.origin == nil {
		e.origin = origin
		e.test.markReduction(origin)
		e.yes.markReduction(origin)
		e.no.markReduction(origin)
	}
}

// Stop at the first rewrite on each path that could shrink. Its arguments
// may need their own reductions to fit.
func (e *bitExpr) retry(plan map[int]comparisonCheck, check comparisonCheck) bool {
	if e.op != "ite" {
		return false
	}
	if o := e.origin; o != nil && o.next == check && e.size > o.minimum {
		plan[o.id] = check
		return true
	}
	test := e.test.retry(plan, check)
	yes := e.yes.retry(plan, check)
	no := e.no.retry(plan, check)
	return test || yes || no
}

func (e *roleExpr) calls(names map[string]bool) {
	if e.op == "call" {
		names[e.name] = true
	}
	for _, arg := range e.args {
		arg.calls(names)
	}
}

// A function can only call earlier declarations. Walk them backward once,
// following ordinary helpers too. A let-bound value already occupies a slot.
func (s *roleSyntax) restoreCalls(e *roleExpr, plan map[int]comparisonCheck) bool {
	needed := make(map[string]bool)
	e.calls(needed)
	changed := false
	for id, d := range slices.Backward(s.decls) {
		if !needed[d.name] || d.result == nil {
			continue
		}
		d.result.calls(needed)
		if d.op == "reduceFn" && plan[id] != writtenBody {
			plan[id] = writtenBody
			changed = true
		}
	}
	return changed
}

// The certificate compares the original and the printed expression at
// every argument, including closed values.
func (p *roleChecker) reduce(d roleDecl, id int, plan map[int]comparisonCheck) {
	params, width := p.fields(d.params)
	if _, err := finiteCases(width); err != nil {
		p.fail("reduce: %v", err)
		return
	}
	env := p.scope(params)
	value := p.expr(env, d.result)
	if d.op == "reduceFn" && value.kind != p.dataType(d.kind) {
		p.fail("%s returns %s, expected %s", d.name, value.kind.name, d.kind)
	}
	if p.err != nil {
		return
	}
	// A nil plan retains all function bodies together. Closed reductions
	// still evaluate in that environment, and every result is read back.
	keep := d.op == "reduceFn" && (plan == nil || plan[id] == writtenBody)
	var expr string
	if keep {
		expr = d.result.source()
	} else {
		expr = residual(value, columns(params), make([]bool, width))
	}
	after, err := p.readReduction(env, expr)
	if d.op == "reduceFn" && !keep {
		check := plan[id]
		if err != nil || !after.fits(value, width, check) {
			candidate := after
			retry := err == nil && check == sharedArms && candidate.fits(value, width, rebuiltArms)
			expr = d.result.source()
			after, err = p.readReduction(env, expr)
			if err == nil && retry {
				after.markAlternative(id, rebuiltArms, candidate)
			}
		} else if check == countUses {
			after.markAlternative(id, sharedArms, value)
		}
	}
	if err != nil {
		p.fail("%v", err)
		return
	}
	if after.kind != value.kind {
		p.fail("reduction changed type %s to %s", value.kind.name, after.kind.name)
		return
	}
	if d.op == "reduceFn" {
		var fields []string
		for _, f := range params {
			fields = append(fields, f.name+": "+f.kind.name)
		}
		expr = fmt.Sprintf("fn %s(%s): %s = %s;", d.name, strings.Join(fields, ", "), d.kind, expr)
		p.functions[d.name] = roleFunction{params, after}
	}
	p.role.reductions = append(p.role.reductions, reduction{expr, width, value.bits, after.bits})
}
