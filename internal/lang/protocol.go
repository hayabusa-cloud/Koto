// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"math"
	"path/filepath"
	"strconv"
	"strings"
	"text/scanner"
	"unicode/utf8"
)

// Protocol uses one host commitment per value, independently of its encoding.
// Registers are numbered by receive order. Resource numbers never enter them.
type Protocol struct {
	Name   string
	Types  []Data
	Inputs []Slot
	Code   []Port
	Source string `json:"-"`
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
	Op    string
	Type  string `json:",omitempty"`
	Size  uint32 `json:",omitempty"`
	Slot  Slot   `json:",omitzero"`
	Value *Word  `json:",omitempty"`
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

// Schema includes only the transitive dependencies of the named message.
// An unused local declaration cannot prevent composition.
func (p *Protocol) Schema(name string) string {
	ids := map[string]string{"Bool": "Bool", "Unit": "Unit"}
	for _, d := range p.Types {
		h := sha256.New()
		fmt.Fprintf(h, "%s %t", d.Name, d.Product)
		for _, m := range d.Members {
			fmt.Fprintf(h, " %s:%s", m.Name, ids[m.Type])
		}
		ids[d.Name] = fmt.Sprintf("%x", h.Sum(nil))
	}
	return ids[name]
}

const protocolFormat = "koto/protocol/1"

func (p *Protocol) Image() []byte {
	data, err := json.Marshal([]any{protocolFormat, p.Source, p})
	if err != nil {
		panic(err)
	}
	return append(data, '\n')
}

// ReadProtocol returns nil for the existing finite and recurring fragments.
func ReadProtocol(path string, data []byte) (*Protocol, error) {
	image := filepath.Ext(path) == ".kir" || path == "-" && bytes.HasPrefix(bytes.TrimSpace(data), []byte("["))
	source := string(data)
	if image {
		var parts []json.RawMessage
		var format string
		if json.Unmarshal(data, &parts) != nil || len(parts) == 0 || json.Unmarshal(parts[0], &format) != nil || format != protocolFormat {
			return nil, nil
		}
		if len(parts) != 3 || json.Unmarshal(parts[1], &source) != nil {
			return nil, fmt.Errorf("%s: bad protocol image", path)
		}
	}
	input := newParser(path, strings.NewReader(source))
	if input.text != "protocol" && !image {
		return nil, nil
	}
	if !utf8.Valid(data) {
		return nil, fmt.Errorf("%s: invalid UTF-8", path)
	}
	p, err := parseProtocol(input)
	if err != nil {
		return nil, err
	}
	p.Source = source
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

type protocolParser struct {
	roleParser
	out    Protocol
	types  map[string]Data
	ctors  map[string]portConstructor
	vars   map[string]typedWord
	slots  map[string]Slot
	names  map[string]bool
	regs   uint32
	closed bool
}

func parseProtocol(in *parser) (*Protocol, error) {
	p := protocolParser{roleParser: roleParser{in}, types: map[string]Data{"Bool": {Name: "Bool", Size: 2, Members: []Member{{"false", "Unit"}, {"true", "Unit"}}}, "Unit": {Name: "Unit", Size: 1}}, ctors: make(map[string]portConstructor), vars: make(map[string]typedWord), slots: make(map[string]Slot), names: make(map[string]bool)}
	p.expect("protocol")
	p.out.Name = p.identifier()
	p.expect("{")
	for p.err == nil && p.text == "type" {
		p.data()
	}
	for p.err == nil && p.text == "resource" {
		p.next()
		p.out.Inputs = append(p.out.Inputs, p.newSlot())
		p.expect(";")
	}
	for p.err == nil && p.text != "return" {
		op := p.text
		p.next()
		a := Port{Op: op}
		if p.closed && op != "release" {
			p.fail("only release and return may follow close")
			break
		}
		switch op {
		case "let":
			name := p.freshName()
			p.expect("=")
			p.vars[name] = p.expr(0)
			p.expect(";")
			continue
		case "recv":
			d := p.typeRef()
			a.Type, a.Size = d.Name, d.Size
			p.expect("as")
			name := p.freshName()
			p.vars[name] = typedWord{d.Name, p.word("input", p.regs, 0)}
			p.regs++
		case "send":
			v := p.expr(0)
			a.Type, a.Size, a.Value = v.kind, p.types[v.kind].Size, v.term
		case "acquire", "accept":
			a.Slot = p.newSlot()
		case "release", "delegate":
			a.Slot = p.owned()
			delete(p.slots, a.Slot.Name)
		case "close":
			p.closed = true
		default:
			p.fail("unexpected protocol operation %q", op)
		}
		if (op == "recv" || op == "send") && p.text == "using" {
			p.next()
			a.Slot = p.owned()
		}
		p.expect(";")
		p.out.Code = append(p.out.Code, a)
		if len(p.out.Code) >= MaxBranchNodes {
			p.fail("protocol exceeds %d instructions", MaxBranchNodes)
		}
	}
	if !p.closed {
		p.fail("protocol requires close before return")
	}
	if len(p.slots) != 0 {
		p.fail("protocol still owns %d resources at return", len(p.slots))
	}
	p.expect("return")
	r := p.expr(0)
	p.expect(";")
	p.expect("}")
	if p.tok != scanner.EOF {
		p.fail("unexpected input after protocol")
	}
	if p.err != nil {
		return nil, p.err
	}
	p.out.Code = append(p.out.Code, Port{Op: "return", Type: r.kind, Size: p.types[r.kind].Size, Value: r.term})
	return &p.out, nil
}

func (p *protocolParser) freshName() string {
	n := p.identifier()
	if p.names[n] || n == "match" || n == "using" || n == "let" {
		p.fail("duplicate or reserved protocol name %q", n)
	}
	p.names[n] = true
	return n
}

func (p *protocolParser) newSlot() Slot {
	k := p.text
	if k != "buffer" && k != "fd" {
		p.fail("expected buffer or fd")
	}
	p.next()
	s := Slot{k, p.freshName()}
	p.slots[s.Name] = s
	return s
}

func (p *protocolParser) owned() Slot {
	n := p.identifier()
	s, ok := p.slots[n]
	if !ok {
		p.fail("resource %q is not owned", n)
	}
	return s
}

func (p *protocolParser) typeRef() Data {
	n := p.text
	p.next()
	d, ok := p.types[n]
	if !ok {
		p.fail("unknown protocol type %q", n)
	}
	return d
}

func (p *protocolParser) data() {
	p.next()
	d := Data{Name: p.freshName()}
	p.expect("=")
	var size uint64
	d.Product = p.text == "("
	if d.Product {
		p.next()
		size = 1
	}
	seen := map[string]bool{}
	for p.err == nil {
		m := Member{Type: "Unit"}
		if d.Product {
			m.Name = p.identifier()
			if seen[m.Name] {
				p.fail("duplicate field %q", m.Name)
			}
			seen[m.Name] = true
			p.expect(":")
			f := p.typeRef()
			m.Type = f.Name
			size *= uint64(f.Size)
		} else {
			m.Name = p.freshName()
			if p.text == "(" {
				p.next()
				m.Type = p.typeRef().Name
				p.expect(")")
			}
			p.ctors[m.Name] = portConstructor{d.Name, m, uint32(size)}
			size += uint64(p.types[m.Type].Size)
		}
		if size > math.MaxUint32 {
			p.fail("cardinality of %q exceeds the 32-bit port", d.Name)
		}
		d.Members = append(d.Members, m)
		if d.Product && p.text != "," || !d.Product && p.text != "|" {
			break
		}
		p.next()
	}
	if d.Product {
		p.expect(")")
	}
	p.expect(";")
	d.Size = uint32(size)
	p.types[d.Name] = d
	p.out.Types = append(p.out.Types, d)
}

func (p *protocolParser) word(op string, n, m uint32, args ...*Word) *Word {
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

func (p *protocolParser) expr(depth int) typedWord {
	if depth > MaxBranchNodes {
		p.fail("protocol expression too deep")
	}
	if p.err != nil {
		return typedWord{}
	}
	v := p.atomWord(depth + 1)
	for p.err == nil && p.text == "." {
		p.next()
		name := p.identifier()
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
		}
	}
	return v
}

func (p *protocolParser) atomWord(depth int) typedWord {
	name := p.text
	p.next()
	switch name {
	case "(":
		p.expect(")")
		return typedWord{"Unit", p.word("lit", 0, 0)}
	case "true":
		return typedWord{"Bool", p.word("lit", 1, 0)}
	case "false":
		return typedWord{"Bool", p.word("lit", 0, 0)}
	case "match":
		return p.matchWord(depth)
	}
	if v, ok := p.vars[name]; ok {
		return v
	}
	if c, ok := p.ctors[name]; ok {
		e := p.word("lit", c.start, 0)
		if c.member.Type != "Unit" || p.text == "(" {
			p.expect("(")
			x := p.expr(depth)
			p.expect(")")
			if x.kind != c.member.Type {
				p.fail("%s expects %s", name, c.member.Type)
			}
			e = p.word("offset", c.start, 0, x.term)
		}
		return typedWord{c.kind, e}
	}
	if d, ok := p.types[name]; ok && d.Product {
		p.expect("(")
		var e *Word
		for i, f := range d.Members {
			if i != 0 {
				p.expect(",")
			}
			x := p.expr(depth)
			if x.kind != f.Type {
				p.fail("field %q expects %s", f.Name, f.Type)
				break
			}
			if i == 0 {
				e = x.term
			} else {
				e = p.word("pair", p.types[f.Type].Size, 0, e, x.term)
			}
		}
		p.expect(")")
		return typedWord{d.Name, e}
	}
	p.fail("unknown protocol value %q", name)
	return typedWord{}
}

// Each payload binder is scoped to one constructor. Ascending tests select
// exactly its interval, even when the final constructor has no payload.
func (p *protocolParser) matchWord(depth int) typedWord {
	p.expect("(")
	v := p.expr(depth)
	d := p.types[v.kind]
	if d.Product || len(d.Members) == 0 {
		p.fail("match requires a sum")
		return typedWord{}
	}
	var out typedWord
	var start uint32
	var limits []uint32
	var arms []*Word
	for i, f := range d.Members {
		if p.err != nil {
			return typedWord{}
		}
		p.expect(",")
		p.expect(f.Name)
		width := p.types[f.Type].Size
		var binder string
		if f.Type != "Unit" {
			p.expect("(")
			binder = p.freshName()
			p.expect(")")
			p.vars[binder] = typedWord{f.Type, p.word("payload", start, width, v.term)}
		}
		p.expect(":")
		x := p.expr(depth)
		if binder != "" {
			delete(p.vars, binder)
			delete(p.names, binder)
		}
		if i != 0 && out.kind != x.kind {
			p.fail("match arms must have the same result type")
		}
		start += width
		limits = append(limits, start)
		arms = append(arms, x.term)
		out = x
	}
	p.expect(")")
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
