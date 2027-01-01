// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package lang implements the finite sequencing and branching source frontend.
package lang

import (
	"fmt"
	"io"
	"maps"
	"strings"
	"text/scanner"
)

type Type string

const (
	Unit Type = "Unit"
	Bool Type = "Bool"
)

type Value struct {
	Type    Type
	Bool    bool
	Name    string            `json:",omitempty"`
	namePos *scanner.Position // Only authored references have a location.
	choice  *boolChoice
}

type Resource struct {
	Kind string
	Name string
	ID   int
}

type SessionAction struct {
	Send bool
	Type Type
}

type Action struct {
	Kind     string
	Value    Value
	Payload  Type
	Resource int
	operand  string            // authored resource name, before a lexical move is erased
	renaming *ownerPermutation // simultaneous physical substitution, erased during specialization
	Position scanner.Position
	Bind     string
}

type Program struct {
	GoHost         *GoBlock `json:"-"`
	Resources      []Resource
	Session        []SessionAction
	HasSession     bool
	Actions        []Action
	Result         Value
	ResultPosition scanner.Position
	Choice         *Choice
	join           *argumentJoin // authored simultaneous binding, before expansion
	control        *control      // scoped binding, before continuation expansion
	authored       *Program      // source witness retained by the expanded root
}

type Choice struct {
	Condition Value
	Yes, No   Program
	Position  scanner.Position
}

type Residual struct {
	Resources  []Resource
	Session    []SessionAction
	HasSession bool
}

type parser struct {
	s         scanner.Scanner
	tok       rune
	text      string
	err       error
	names     map[string]int
	hostStart int
	goHost    *GoBlock
	depth     int // inside a reset or shift block
}

func newParser(name string, input io.Reader) *parser {
	p := &parser{names: make(map[string]int)}
	p.s.Init(input)
	p.s.Filename = name
	p.s.Error = func(s *scanner.Scanner, msg string) {
		if p.err == nil {
			p.err = fmt.Errorf("%s: %s", s.Position, msg)
		}
	}
	p.next()
	return p
}

func parseFinite(input *parser) (Program, error) {
	p, err := parseSource(input)
	if err == nil && p.hasControl() {
		return p.expandControl()
	}
	if err != nil || !p.hasJoin() {
		return p, err
	}
	return p.expandJoins()
}

// ParseContinuation reads a body at a recorded instruction. Only declaration
// slots survive lexical resource moves. Lean recovers the scalar names and
// checks the body against the saved state, including both arms of every if.
func (p Program) ParseContinuation(name string, input io.Reader) (Program, error) {
	if name == "" {
		name = "edit"
	}
	s := newParser(name, input)
	for _, r := range p.Resources {
		s.names[r.Name] = r.ID
	}
	body := s.body(s.names)
	if s.tok != scanner.EOF {
		s.fail("unexpected input after return or terminal conditional")
	}
	if s.err != nil {
		return Program{}, s.err
	}
	if body.hasControl() || body.hasJoin() || body.hasMoves() {
		return Program{}, fmt.Errorf("%s: edit requires a continuation body without control blocks, argument joins or resource moves", name)
	}
	body.Resources = p.Resources
	return body, nil
}

func parseSource(p *parser) (Program, error) {
	var result Program
	for p.text == "resource" && p.err == nil {
		p.next()
		kind := p.text
		if kind != "fd" && kind != "buffer" {
			p.fail("expected resource kind fd or buffer")
		}
		p.next()
		name := p.text
		if p.tok != scanner.Ident {
			p.fail("expected a resource name")
		}
		if _, exists := p.names[name]; exists {
			p.fail("duplicate resource %q", name)
		}
		id := len(result.Resources)
		p.names[name] = id
		result.Resources = append(result.Resources, Resource{kind, name, id})
		p.next()
		p.expect(";")
	}
	p.expect("session")
	if p.text == "none" {
		p.next()
	} else {
		result.HasSession = true
		for (p.text == "!" || p.text == "?") && p.err == nil {
			send := p.text == "!"
			p.next()
			payload := p.payload()
			p.expect(".")
			result.Session = append(result.Session, SessionAction{send, payload})
		}
		p.expect("end")
	}
	p.expect(";")
	body := p.body(p.names)
	result.Actions, result.Result, result.Choice = body.Actions, body.Result, body.Choice
	result.join = body.join
	result.control = body.control
	result.ResultPosition = body.ResultPosition
	p.hostBlock()
	result.GoHost = p.goHost
	if p.tok != scanner.EOF {
		p.fail("unexpected input after return or terminal conditional")
	}
	if p.err != nil {
		return Program{}, p.err
	}
	return result, nil
}

func (p Program) resourceName(a Action) string {
	if a.operand != "" {
		return a.operand
	}
	return p.Resources[a.Resource].Name
}

func (p *parser) body(inherited map[string]int) Program {
	var result Program
	owners := maps.Clone(inherited)
	for p.text != "return" && p.text != "if" && p.err == nil {
		a := Action{Kind: p.text, Position: p.s.Position}
		switch a.Kind {
		case "let":
			p.next()
			if p.text == "(" {
				result.join = p.argumentJoin(owners, a.Position)
				return result
			}
			a.Bind = p.bindingName("let")
			p.expect("=")
			a.Value = p.value()
			if c := p.controlBinding(a.Value.Name, a.Bind, a.Position, owners); c != nil {
				result.control = c
				return result
			}
			if id, resource := owners[a.Value.Name]; resource && a.Value.Name != "" {
				a.Kind, a.Resource = "move", id
				owners[a.Bind] = id
			}
		case "send":
			p.next()
			a.Value = p.value()
		case "recv":
			p.next()
			a.Payload = p.payload()
			if p.text == "as" {
				p.next()
				a.Bind = p.bindingName("as")
			}
		case "close":
			p.next()
		case "release":
			p.next()
			id, exists := owners[p.text]
			if !exists {
				p.fail("unknown resource %q", p.text)
			}
			if _, declared := p.names[p.text]; !declared {
				a.operand = p.text
			}
			a.Resource = id
			p.next()
		default:
			if p.tok == scanner.EOF {
				p.fail("expected return or if before end of file")
			} else {
				p.fail("expected send, recv, close, release, let, return, or if; found %q", a.Kind)
			}
		}
		p.expect(";")
		result.Actions = append(result.Actions, a)
	}
	if p.text == "if" {
		choice := &Choice{Position: p.s.Position}
		p.next()
		choice.Condition = p.value()
		p.expect("{")
		choice.Yes = p.body(owners)
		p.expect("}")
		if p.depth > 0 && p.text != "else" {
			choice.No = p.body(owners)
		} else {
			p.expect("else")
			p.expect("{")
			choice.No = p.body(owners)
			p.expect("}")
		}
		result.Choice = choice
		return result
	}
	p.expect("return")
	result.ResultPosition = p.s.Position
	result.Result = p.value()
	if c := p.controlBinding(result.Result.Name, "", result.ResultPosition, owners); c != nil {
		result.control = c
		return result
	}
	p.expect(";")
	return result
}

func scanToken(s *scanner.Scanner) (rune, string) {
	tok := s.Scan()
	text := s.TokenText()
	if (tok == '&' || tok == '|' || tok == '=') && s.Peek() == tok || tok == '!' && s.Peek() == '=' {
		pos := s.Position
		text += string(s.Next())
		s.Position = pos
	}
	return tok, text
}

func (p *parser) next() { p.tok, p.text = scanToken(&p.s) }

func (p *parser) bindingName(after string) string {
	name := p.text
	if p.tok != scanner.Ident || name == "_" || reserved(name) {
		p.fail("expected a value name after %s", after)
	}
	if _, exists := p.names[name]; exists {
		p.fail("value name %q shadows a resource", name)
	}
	p.next()
	return name
}
func (p *parser) fail(format string, args ...any) {
	if p.err == nil {
		p.err = fmt.Errorf("%s: %s", p.s.Position, fmt.Sprintf(format, args...))
	}
}
func (p *parser) expect(text string) {
	if p.text != text {
		if p.tok == scanner.EOF {
			p.fail("expected %q before end of file", text)
		} else {
			p.fail("expected %q, found %q", text, p.text)
		}
		return
	}
	p.next()
}
func (p *parser) payload() Type {
	t := Type(p.text)
	if t != Unit && t != Bool {
		p.fail("expected Unit or Bool")
	}
	p.next()
	return t
}
func (p *parser) atom() Value {
	switch p.text {
	case "true", "false":
		v := Value{Type: Bool, Bool: p.text == "true"}
		p.next()
		return v
	case "(":
		p.next()
		if p.text != ")" {
			v := p.value()
			p.expect(")")
			return v
		}
		p.expect(")")
		return Value{Type: Unit}
	default:
		// Resource declarations accept keyword names, such as "session".
		_, resource := p.names[p.text]
		if p.tok == scanner.Ident && (resource || !reserved(p.text)) {
			v := Value{Name: p.text, namePos: new(p.s.Position)}
			p.next()
			return v
		}
		p.fail("expected (), true, false, or a value name")
		return Value{}
	}
}

// ResidualAfter checks a path of resolved actions against the initial
// resources and session. The path can end at any committed prefix.
func (p Program) ResidualAfter(actions []Action) (Residual, error) {
	owned := make([]bool, len(p.Resources))
	for i := range owned {
		owned[i] = true
	}
	position, hasSession := 0, p.HasSession
	for _, a := range actions {
		fail := func(format string, args ...any) (Residual, error) {
			return Residual{}, fmt.Errorf("%s: %s", a.Position, fmt.Sprintf(format, args...))
		}
		switch a.Kind {
		case "release":
			if !owned[a.Resource] {
				return fail("resource %q was already released", p.Resources[a.Resource].Name)
			}
			owned[a.Resource] = false
		case "close":
			if !hasSession || position != len(p.Session) {
				return fail("close requires the end session")
			}
			hasSession = false
		case "send", "recv":
			if !hasSession || position == len(p.Session) {
				return fail("%s has no matching session action", a.Kind)
			}
			want := p.Session[position]
			t := a.Payload
			if a.Kind == "send" {
				t = a.Value.Type
			}
			if want.Send != (a.Kind == "send") || want.Type != t {
				direction := "recv"
				if want.Send {
					direction = "send"
				}
				return fail("%s %s does not match session frontier: expected %s %s", a.Kind, t, direction, want.Type)
			}
			position++
		}
	}
	out := Residual{HasSession: hasSession, Session: p.Session[position:]}
	for i, r := range p.Resources {
		if owned[i] {
			out.Resources = append(out.Resources, r)
		}
	}
	return out, nil
}

func (p Program) BindingKey(a Action) string {
	switch a.Kind {
	case "release":
		return "release." + p.Resources[a.Resource].Name
	case "send":
		return "send." + strings.ToLower(string(a.Value.Type))
	case "recv":
		return "recv." + strings.ToLower(string(a.Payload))
	default:
		return a.Kind
	}
}
