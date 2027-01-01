// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package lang

import (
	"fmt"
	"math/bits"
	"reflect"
	"slices"
	"text/scanner"
)

type service struct {
	state, input, reply *roleType
	step                roleFunction
	laws                []*bitExpr
	positions           []scanner.Position
}

// ServiceReport contains the public types and obligations needed to review
// the local rule. The implementation and the host are not part of a law.
type ServiceReport struct {
	State string   `json:"state"`
	Input string   `json:"input"`
	Reply string   `json:"reply"`
	Laws  []string `json:"laws"`
	Cases int      `json:"cases"`
}

func finiteCases(width int) (int, error) {
	if width >= bits.Len(MaxBranchNodes) {
		return 0, fmt.Errorf("exhaustive check of %d bits exceeds %d cases", width, MaxBranchNodes)
	}
	return 1 << width, nil
}

func assignment(env []bool, index int) {
	for i := range env {
		env[i] = index&(1<<(len(env)-i-1)) != 0
	}
}

// serve(s, f) has no runtime primitive. Its body is exactly one receive,
// one send, and a back edge. The reply and next state use the same slots.
func (p *roleChecker) serve(s *serviceSyntax) error {
	r := p.role
	if len(r.Program.Resources) != 0 {
		return fmt.Errorf("%s: serve requires a pure transition; use an explicit session for retained resources", s.pos)
	}
	f, ok := p.functions[s.step]
	if !ok || len(f.params) != 2 {
		return fmt.Errorf("%s: serve needs a function of state and input, got %q", s.pos, s.step)
	}
	state, input := f.params[0].kind, f.params[1].kind
	result := f.result.kind
	if len(result.fields) != 2 || result.fields[1].kind != state {
		return fmt.Errorf("%s: %s must return a record with a reply and a successor of type %s", s.pos, s.step, state.name)
	}
	initial := p.expr(nil, s.initial)
	if p.err != nil {
		return p.err
	}
	if initial.kind != state {
		return fmt.Errorf("%s: serve needs initial state %s, got %s", s.pos, state.name, initial.kind.name)
	}
	reply := result.fields[0].kind
	r.service = &service{state: state, input: input, reply: reply, step: f}
	r.start = &roleCall{pos: s.pos, name: s.step, args: []roleValue{initial}}
	r.Contract = &ServiceReport{State: state.name, Input: input.name, Reply: reply.name, Laws: []string{}}
	if err := p.checkLaws(s); err != nil {
		return err
	}
	r.word = []roleMessage{{kind: input}, {send: true, kind: reply}}
	next := roleValue{state, f.result.bits[reply.width:]}
	body := &roleBody{op: "become", call: &roleCall{pos: s.pos, name: s.step, args: []roleValue{next}}}
	for i := reply.width - 1; i >= 0; i-- {
		body = &roleBody{op: "send", pos: s.pos, bit: f.result.bits[i], next: body}
	}
	for range input.width {
		body = &roleBody{op: "recv", pos: s.pos, next: body}
	}
	r.states = []roleState{{s.step, f.params[:1], state.width, literal(true), body}}
	return nil
}

// Bind law parameters to the public transition, never to the helper's locals.
// The counterexample search uses the same bit order as Contract.every in Lean.
func (p *roleChecker) checkLaws(s *serviceSyntax) error {
	r := p.role
	svc := r.service
	width := svc.state.width + svc.input.width
	cases, err := finiteCases(width)
	if err != nil {
		return fmt.Errorf("%s: serve: %w", s.pos, err)
	}
	r.Contract.Cases = cases
	seen := make(map[string]bool)
	for _, law := range s.laws {
		if seen[law.name] {
			return fmt.Errorf("%s: duplicate law %q", law.pos, law.name)
		}
		seen[law.name] = true
		p.pos = law.pos
		fields := []roleField{{law.params[0].name, svc.state}, {law.params[1].name, svc.input}, {law.params[2].name, svc.step.result.kind}}
		test := p.asBool(p.expr(p.scope(fields), law.result))
		if p.err != nil {
			return p.err
		}
		r.Contract.Laws = append(r.Contract.Laws, law.name)
		svc.laws = append(svc.laws, test)
		svc.positions = append(svc.positions, law.pos)
	}
	return r.satisfies(r)
}

func (r *Role) satisfies(required *Role) error {
	contract := required.service
	if len(contract.laws) == 0 {
		return nil
	}
	svc := r.service
	width := svc.state.width + svc.input.width
	env := make([]bool, width+svc.step.result.kind.width)
	for index := range required.Contract.Cases {
		assignment(env[:width], index)
		for i, e := range svc.step.result.bits {
			env[width+i] = e.eval(env[:width])
		}
		for i, test := range contract.laws {
			if !test.eval(env) {
				return fmt.Errorf("%s: law %s fails: reduce %s(%s, %s); got %s",
					contract.positions[i], required.Contract.Laws[i], r.start.name,
					svc.state.value(env), svc.input.value(env[svc.state.width:]), svc.step.result.kind.value(env[width:]))
			}
		}
	}
	return nil
}

// WithContract returns a role whose certificates also prove the reference
// laws. Helpers in the laws were resolved in the reference's own scope.
func (r *Role) WithContract(required *Role) (*Role, error) {
	if r.service == nil || required == nil || required.service == nil || len(required.service.laws) == 0 {
		return nil, fmt.Errorf("expected a service and a reference service with at least one law")
	}
	if !reflect.DeepEqual(r.word, required.word) || !reflect.DeepEqual(r.service.state, required.service.state) {
		return nil, fmt.Errorf("service changes the nominal state, input or reply type")
	}
	if !slices.Equal(r.entries[0].args, required.entries[0].args) {
		return nil, fmt.Errorf("service changes the initial state")
	}
	if err := r.satisfies(required); err != nil {
		return nil, err
	}
	checked := *r
	checked.required = required
	return &checked, nil
}

func (r *Role) Reference() *Role { return r.required }
