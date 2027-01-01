// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"fmt"
	"go/format"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// Emit the arithmetic as straight-line unsigned code. The intermediate
// variables also keep constant expressions in unselected arms from overflowing
// at compile time. Division and remainder have positive constant divisors.
type expression struct {
	b     *strings.Builder
	cells []int
	next  int
}

// A match on a sum can reconstruct its final alternative at exactly
// the input rank. The lower arm may implement a different decision.
// Keep the source and its storage layout intact for the proof checker.
func forwardRank(w *lang.Word, sizes []uint32) *lang.Word {
	if w.Op != "case" {
		return w
	}
	v, a, b := w.Args[0], forwardRank(w.Args[1], sizes), forwardRank(w.Args[2], sizes)
	if v.Op == "input" && b.Op == "offset" && b.N == w.N && w.N < sizes[v.N] {
		p := b.Args[0]
		if p.Op == "payload" && p.N == w.N && p.M == sizes[v.N]-w.N &&
			p.Args[0].Op == "input" && p.Args[0].N == v.N {
			if w.N == 1 && a.Op == "lit" && a.N == 0 {
				return v
			}
			b = v
		}
	}
	if a == w.Args[1] && b == w.Args[2] {
		return w
	}
	return &lang.Word{Op: "case", N: w.N, Args: []*lang.Word{v, a, b}}
}

func (e *expression) value(w *lang.Word) string {
	if w.Op == "input" {
		return fmt.Sprintf("s.data[%d]", e.cells[w.N])
	}
	args := make([]string, len(w.Args))
	for i, a := range w.Args {
		args[i] = e.value(a)
	}
	name := fmt.Sprintf("v%d", e.next)
	e.next++
	fmt.Fprintf(e.b, "%s := ", name)
	switch w.Op {
	case "lit":
		fmt.Fprintf(e.b, "uint32(%d)\n", w.N)
	case "offset":
		fmt.Fprintf(e.b, "%d + %s\n", w.N, args[0])
	case "pair":
		fmt.Fprintf(e.b, "%s * %d + %s\n", args[0], w.N, args[1])
	case "field":
		fmt.Fprintf(e.b, "(%s / %d) %% %d\n", args[0], w.N, w.M)
	case "payload":
		fmt.Fprintf(e.b, "uint32(0)\nif %s >= %d { %s = (%s - %d) %% %d }\n", args[0], w.N, name, args[0], w.N, w.M)
	case "case":
		fmt.Fprintf(e.b, "%s\nif %s < %d { %s = %s }\n", args[2], args[0], w.N, name, args[1])
	}
	return name
}

// GeneratePort fuses the return into the last commit. All protocol metadata,
// constructor names and ownership evidence disappear from the machine.
func GeneratePort(p *lang.Protocol, binding Binding) ([]byte, error) {
	var b strings.Builder
	name := binding.Machine
	layout := p.Storage()
	b.WriteString(binding.header())
	fmt.Fprintf(&b, "// %s is single-owner. Keep its host through outstanding operations.\ntype %s struct { position uint32\n", name, name)
	if n := layout.Width; n != 0 {
		fmt.Fprintf(&b, "data [%d]uint32\n", n)
	}
	b.WriteString("}\n")
	fmt.Fprintf(&b, "type %sInvalid struct{}\nfunc (%sInvalid) Error() string {return \"invalid protocol reply or position\"}\n", name, name)
	fmt.Fprintf(&b, "func (s *%s) Step(host *%s) (progress uint64, result uint32, done bool, err error) {\n", name, binding.Host)
	if body := sharedBody(p, binding, layout); body != "" {
		b.WriteString(body)
		return format.Source([]byte(b.String()))
	}
	b.WriteString("switch s.position {\n")
	var sizes []uint32
	rank := func(w *lang.Word) string {
		return (&expression{b: &b, cells: layout.Cells}).value(forwardRank(w, sizes))
	}
	for i, a := range p.Code {
		fmt.Fprintf(&b, "case %d:\n", i)
		if a.Op == "return" {
			v := rank(a.Value)
			fmt.Fprintf(&b, "return progress,%s,true,nil\n", v)
			break
		}
		arg := ""
		if a.Op == "send" {
			arg = rank(a.Value)
		}
		if a.Op == "recv" {
			b.WriteString("var input uint32\ninput, ")
		}
		fmt.Fprintf(&b, "progress,err = host.%s\nif err!=nil {return progress,0,false,err}\n", binding.portCall(i, a, arg))
		if a.Op == "recv" {
			fmt.Fprintf(&b, "if input >= %d { s.position = ^uint32(0);return progress,0,false,%sInvalid{} }\n", a.Size, name)
			if cell := layout.Cells[len(sizes)]; cell < layout.Width {
				fmt.Fprintf(&b, "s.data[%d] = input\n", cell)
			}
			sizes = append(sizes, a.Size)
		}
		fmt.Fprintf(&b, "s.position=%d\n", i+1)
		if i+2 == len(p.Code) {
			b.WriteString("fallthrough\n")
		} else {
			b.WriteString("return progress,0,false,nil\n")
		}
	}
	fmt.Fprintf(&b, "}\nreturn 0,0,false,%sInvalid{}\n}\n", name)
	return format.Source([]byte(b.String()))
}
