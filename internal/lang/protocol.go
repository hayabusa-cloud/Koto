// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"strings"
	"text/scanner"
	"unicode/utf8"
)

// Protocol uses one host commitment per value, independently of its encoding.
// Registers are numbered by receive order. Resource numbers never enter them.
type Protocol struct {
	Name    string
	Types   []Data
	Inputs  []Slot
	Code    []Port
	Source  string   `json:"-"`
	GoHost  *GoBlock `json:"-"`
	schemas map[string]string
	slotIDs map[Slot]int
	choices []portChoice
	terms   []*Word // normalized outputs before substituting decision trees
}

type Slot struct{ Kind, Name string }

type Data struct {
	Name    string
	Product bool
	Members []Member
	Size    uint32
}
type Member struct{ Name, Type string }

type Port struct {
	Op       string
	Type     string           `json:",omitempty"`
	Size     uint32           `json:",omitempty"`
	Slot     Slot             `json:",omitzero"`
	Value    *Word            `json:",omitempty"`
	Position scanner.Position `json:"-"`
}

// Word is a closed arithmetic expression over earlier receives. For "case"
// the first argument is the discriminator and the last two are the arms.
type Word struct {
	Op    string
	N, M  uint32
	Args  []*Word `json:",omitempty"`
	nodes int
}

func (a Port) Key() string {
	key := a.Op
	if a.Type != "" {
		key += "." + a.Type
	}
	if a.Slot.Name != "" {
		key += "." + a.Slot.Name
	}
	return key
}

// RequiredBindings collects the host calls before the final local return.
func (p *Protocol) RequiredBindings() map[string]bool {
	keys := make(map[string]bool)
	for _, op := range p.Code[:len(p.Code)-1] {
		keys[op.Key()] = true
	}
	return keys
}

// Schema includes only the transitive dependencies of the named message.
// An unused local declaration cannot prevent composition.
func (p *Protocol) Schema(name string) string {
	if name == "Bool" || name == "Unit" {
		return name
	}
	return p.schemas[name]
}

// Members refer only to earlier declarations, so each schema is final here.
func (p *Protocol) addType(d Data) {
	h := sha256.New()
	fmt.Fprintf(h, "%s %t", d.Name, d.Product)
	for _, m := range d.Members {
		fmt.Fprintf(h, " %s:%s", m.Name, p.Schema(m.Type))
	}
	if p.schemas == nil {
		p.schemas = make(map[string]string)
	}
	p.schemas[d.Name] = fmt.Sprintf("%x", h.Sum(nil))
	p.Types = append(p.Types, d)
}

const protocolFormat = "koto/protocol/1"

func (p *Protocol) Image() []byte {
	data, err := json.Marshal([]any{protocolFormat, p.Source, p})
	if err != nil {
		panic(err)
	}
	return append(data, '\n')
}

// ReadProtocol returns nil for other program forms.
func ReadProtocol(path string, data []byte) (*Protocol, error) {
	var input *parser
	var source string
	image := isImage(path, data)
	if image {
		tag, d := imageHeader(data)
		if tag != protocolFormat {
			return nil, nil
		}
		if d.Decode(&source) != nil {
			return nil, fmt.Errorf("%s: expected source text in %s image", path, tag)
		}
		input = newParser(path, strings.NewReader(source))
	} else {
		input = newParser(path, bytes.NewReader(data))
		if input.text != "protocol" {
			return nil, nil
		}
		source = string(data)
	}
	if !utf8.Valid(data) {
		return nil, fmt.Errorf("%s: invalid UTF-8 in protocol", path)
	}
	s, err := parseProtocolSyntax(input)
	if err != nil {
		return nil, err
	}
	p, err := s.elaborate()
	if err != nil {
		return nil, err
	}
	p.Source = source
	p.GoHost = input.goHost
	if image && !bytes.Equal(data, p.Image()) {
		return nil, fmt.Errorf("%s: protocol image differs from its canonical source lowering", path)
	}
	return p, nil
}

type typedWord struct {
	kind string
	term *Word
}
type portConstructor struct {
	kind   string
	member Member
	start  uint32
}

type protocolChecker struct {
	pos     scanner.Position
	err     error
	types   map[string]Data
	ctors   map[string]portConstructor
	vars    map[string]typedWord
	slots   map[string]Slot
	names   map[string]bool
	choices []portChoice
	lowered map[*Word]*Word
}

func (p *protocolChecker) fail(format string, args ...any) {
	if p.err == nil {
		p.err = fmt.Errorf("%s: %s", p.pos, fmt.Sprintf(format, args...))
	}
}

func protocolTypes() map[string]Data {
	return map[string]Data{
		"Bool": {Name: "Bool", Size: 2, Members: []Member{{"false", "Unit"}, {"true", "Unit"}}},
		"Unit": {Name: "Unit", Size: 1},
	}
}

func (s *portStmt) emitsInstruction() bool {
	return s.op != "let" && s.op != "resource"
}

func (s *protocolSyntax) elaborate() (*Protocol, error) {
	p := protocolChecker{
		types: protocolTypes(),
		ctors: make(map[string]portConstructor),
		vars:  make(map[string]typedWord),
		slots: make(map[string]Slot),
		names: make(map[string]bool),
	}
	out := &Protocol{Name: s.name}
	for _, d := range s.types {
		p.pos = d.pos
		decl := p.data(d.Data)
		if p.err != nil {
			return nil, p.err
		}
		out.addType(decl)
	}
	// Each executable statement lowers to one instruction, including return.
	// Reserve the table once without reserving rows for erased bindings.
	n := 0
	for i := range s.body {
		if s.body[i].emitsInstruction() {
			n++
		}
	}
	out.Code = make([]Port, 0, min(n, MaxBranchNodes))
	var regs uint32
	closed := false
	for _, stmt := range s.body {
		p.pos = stmt.pos
		if closed && stmt.op != "release" && stmt.op != "return" {
			p.fail("only release and return may follow close")
			return nil, p.err
		}
		a := Port{Op: stmt.op, Position: stmt.pos}
		switch stmt.op {
		case "resource", "acquire", "accept":
			a.Slot = stmt.slot
			p.freshName(a.Slot.Name)
			p.slots[a.Slot.Name] = a.Slot
			// The proof still names a slot after release or delegation.
			if out.slotIDs == nil {
				out.slotIDs = make(map[Slot]int)
			}
			out.slotIDs[a.Slot] = len(out.slotIDs)
			if stmt.op == "resource" {
				out.Inputs = append(out.Inputs, a.Slot)
			}
		case "let":
			// Payload bindings in the initializer end before this name enters scope.
			value := p.expr(stmt.value)
			p.pos = stmt.pos
			p.freshName(stmt.name)
			p.vars[stmt.name] = value
		case "recv":
			d := p.typeRef(stmt.kind)
			a.Type, a.Size = d.Name, d.Size
			p.freshName(stmt.name)
			p.vars[stmt.name] = typedWord{d.Name, p.word("input", regs, 0)}
			regs++
		case "send", "return":
			if stmt.op == "return" {
				if !closed {
					p.fail("protocol requires close before return")
				}
				if len(p.slots) != 0 {
					p.fail("protocol still owns %d resources at return", len(p.slots))
				}
			}
			v := p.expr(stmt.value)
			a.Type, a.Size, a.Value = v.kind, p.types[v.kind].Size, v.term
		case "release", "delegate":
			a.Slot = p.owned(stmt.slot.Name)
			delete(p.slots, a.Slot.Name)
		case "close":
			closed = true
		}
		if (stmt.op == "recv" || stmt.op == "send") && stmt.slot.Name != "" {
			a.Slot = p.owned(stmt.slot.Name)
		}
		if p.err != nil {
			return nil, p.err
		}
		if stmt.emitsInstruction() {
			out.Code = append(out.Code, a)
			if len(out.Code) > MaxBranchNodes {
				p.fail("protocol exceeds %d instructions", MaxBranchNodes)
				return nil, p.err
			}
		}
	}
	if len(p.choices) != 0 {
		out.choices = p.choices
		out.terms = make([]*Word, len(out.Code))
		for i, op := range out.Code {
			if op.Value != nil {
				out.terms[i] = op.Value
				out.Code[i].Value = p.lower(op.Value)
			}
		}
	}
	return out, nil
}

func (p *protocolChecker) freshName(n string) {
	if p.names[n] || n == "match" || n == "using" || n == "let" {
		p.fail("duplicate or reserved protocol name %q", n)
	}
	p.names[n] = true
}

func (p *protocolChecker) owned(n string) Slot {
	s, ok := p.slots[n]
	if !ok {
		p.fail("resource %q is not owned", n)
	}
	return s
}

func (p *protocolChecker) typeRef(n string) Data {
	d, ok := p.types[n]
	if !ok {
		p.fail("unknown protocol type %q", n)
	}
	return d
}

func (p *protocolChecker) data(d Data) Data {
	p.freshName(d.Name)
	var size uint64
	if d.Product {
		size = 1
	}
	seen := map[string]bool{}
	for _, m := range d.Members {
		t := p.typeRef(m.Type)
		if d.Product {
			if seen[m.Name] {
				p.fail("duplicate field %q", m.Name)
			}
			seen[m.Name] = true
			size *= uint64(t.Size)
		} else {
			p.freshName(m.Name)
			p.ctors[m.Name] = portConstructor{d.Name, m, uint32(size)}
			size += uint64(t.Size)
		}
		if size > math.MaxUint32 {
			p.fail("cardinality of %q exceeds the 32-bit port", d.Name)
		}
		if p.err != nil {
			return Data{}
		}
	}
	d.Size = uint32(size)
	p.types[d.Name] = d
	return d
}

func (p *protocolChecker) word(op string, n, m uint32, args ...*Word) *Word {
	w := &Word{op, n, m, args, 1}
	for _, x := range args {
		if x != nil {
			w.nodes += x.nodes
		}
	}
	if w.nodes > MaxBranchNodes {
		p.fail("expanded protocol expression exceeds %d nodes", MaxBranchNodes)
	}
	return w
}

func (p *protocolChecker) expr(e *portExpr) typedWord {
	if p.err != nil {
		return typedWord{}
	}
	p.pos = e.pos
	v := p.atomWord(e)
	for _, name := range e.fields {
		d := p.types[v.kind]
		stride := d.Size
		found := false
		if d.Product {
			for _, m := range d.Members {
				width := p.types[m.Type].Size
				stride /= width
				if m.Name == name {
					v = typedWord{m.Type, p.word("field", stride, width, v.term)}
					found = true
					break
				}
			}
		}
		if !found {
			p.fail("%s has no field %q", d.Name, name)
			return typedWord{}
		}
	}
	return v
}

func (p *protocolChecker) atomWord(e *portExpr) typedWord {
	if len(e.rows) != 0 {
		return p.choose(e)
	}
	name := e.name
	switch name {
	case "()":
		return typedWord{"Unit", p.word("lit", 0, 0)}
	case "true":
		return typedWord{"Bool", p.word("lit", 1, 0)}
	case "false":
		return typedWord{"Bool", p.word("lit", 0, 0)}
	case "match":
		return p.matchWord(e)
	}
	if v, ok := p.vars[name]; ok {
		if len(e.args) != 0 {
			p.fail("%s is not a constructor", name)
		}
		return v
	}
	if c, ok := p.ctors[name]; ok {
		if len(e.args) == 0 && c.member.Type == "Unit" {
			return typedWord{c.kind, p.word("lit", c.start, 0)}
		}
		if len(e.args) != 1 {
			p.fail("%s expects one %s argument", name, c.member.Type)
			return typedWord{}
		}
		x := p.expr(e.args[0])
		if x.kind != c.member.Type {
			p.fail("%s expects %s", name, c.member.Type)
		}
		return typedWord{c.kind, p.word("offset", c.start, 0, x.term)}
	}
	if d, ok := p.types[name]; ok && d.Product {
		if len(e.args) != len(d.Members) {
			p.fail("%s expects %d fields", name, len(d.Members))
			return typedWord{}
		}
		var term *Word
		for i, f := range d.Members {
			x := p.expr(e.args[i])
			if x.kind != f.Type {
				p.fail("field %q expects %s", f.Name, f.Type)
				break
			}
			if i == 0 {
				term = x.term
			} else {
				term = p.word("pair", p.types[f.Type].Size, 0, term, x.term)
			}
		}
		return typedWord{d.Name, term}
	}
	p.fail("unknown protocol value %q", name)
	return typedWord{}
}

// Each payload binder is scoped to one constructor. Ascending tests select
// exactly its interval, even when the final constructor has no payload.
func (p *protocolChecker) matchWord(e *portExpr) typedWord {
	v := p.expr(e.args[0])
	d := p.types[v.kind]
	if d.Product || len(d.Members) == 0 {
		p.fail("match requires a sum")
		return typedWord{}
	}
	if len(e.arms) != len(d.Members) {
		p.fail("match on %s requires %d arms", d.Name, len(d.Members))
		return typedWord{}
	}
	var out typedWord
	var start uint32
	var limits []uint32
	var arms []*Word
	for i, f := range d.Members {
		arm := e.arms[i]
		p.pos = arm.value.pos
		if arm.name != f.Name {
			p.fail("expected match arm %q, found %q", f.Name, arm.name)
			return typedWord{}
		}
		width := p.types[f.Type].Size
		if (arm.binder != "") != (f.Type != "Unit") {
			p.fail("invalid payload binding for %s", f.Name)
			return typedWord{}
		}
		if arm.binder != "" {
			p.freshName(arm.binder)
			p.vars[arm.binder] = typedWord{f.Type, p.word("payload", start, width, v.term)}
		}
		x := p.expr(arm.value)
		if arm.binder != "" {
			delete(p.vars, arm.binder)
			delete(p.names, arm.binder)
		}
		if i != 0 && out.kind != x.kind {
			p.fail("match arms must have the same result type")
		}
		if p.err != nil {
			return typedWord{}
		}
		start += width
		limits = append(limits, start)
		arms = append(arms, x.term)
		out = x
	}
	for i := len(arms) - 2; i >= 0; i-- {
		out.term = p.word("case", limits[i], 0, v.term, arms[i], out.term)
	}
	return out
}

func (w *Word) Eval(inputs []uint32) uint32 {
	at := func(i int) uint32 { return w.Args[i].Eval(inputs) }
	switch w.Op {
	case "lit":
		return w.N
	case "input":
		return inputs[w.N]
	case "offset":
		return w.N + at(0)
	case "pair":
		return at(0)*w.N + at(1)
	case "field":
		return at(0) / w.N % w.M
	case "payload":
		x := at(0)
		if x < w.N {
			return 0
		}
		return (x - w.N) % w.M
	case "case":
		if at(0) < w.N {
			return at(1)
		}
		return at(2)
	}
	panic("unknown protocol word " + strconv.Quote(w.Op))
}
