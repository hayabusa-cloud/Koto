// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

const imageFormat = "koto/ir/1"

// Endpoint carries a checked graph when the input is a portable image.
type Endpoint struct {
	Program
	Source string
	Image  []Instruction
	tree   *Tree
	out    BranchResult
}

func ReadEndpoint(path string, data []byte) (Endpoint, error) {
	if filepath.Ext(path) == ".kir" {
		return readEndpointImage(path, data)
	}
	p, err := Parse(path, bytes.NewReader(data))
	return Endpoint{Program: p, Source: string(data)}, err
}

// ReadEndpointStream recognizes an image by its opening JSON array.
// Endpoint source starts with a declaration, statement, or comment.
func ReadEndpointStream(data []byte) (Endpoint, error) {
	if bytes.HasPrefix(bytes.TrimLeft(data, " \t\r\n"), []byte("[")) {
		return readEndpointImage("-", data)
	}
	return ReadEndpoint("-", data)
}

func readEndpointImage(path string, data []byte) (Endpoint, error) {
	source, rows, err := imageParts(path, data)
	if err != nil {
		return Endpoint{}, err
	}
	return decodeFinite(path, source, rows)
}

func imageParts(path string, data []byte) (string, []any, error) {
	// encoding/json would replace malformed source bytes with U+FFFD.
	if !utf8.Valid(data) {
		return "", nil, fmt.Errorf("%s: invalid UTF-8 in endpoint image", path)
	}
	d := json.NewDecoder(bytes.NewReader(data))
	d.UseNumber()
	var form []any
	if err := d.Decode(&form); err != nil {
		return "", nil, fmt.Errorf("%s: invalid IR: %w", path, err)
	}
	if d.Decode(new(any)) != io.EOF || len(form) != 3 || form[0] != imageFormat {
		return "", nil, fmt.Errorf("%s: expected one %s image", path, imageFormat)
	}
	source, ok := form[1].(string)
	rows, graph := form[2].([]any)
	if !ok || !graph || len(rows) == 0 || len(rows) > MaxBranchNodes {
		return "", nil, fmt.Errorf("%s: expected source text and 1 to %d instructions", path, MaxBranchNodes)
	}
	return source, rows, nil
}

func decodeFinite(path, source string, rows []any) (Endpoint, error) {
	p, err := Parse(path, strings.NewReader(source))
	if err != nil {
		return Endpoint{}, err
	}
	tree, out, err := Elaborate(p)
	if err != nil {
		return Endpoint{}, err
	}
	code := make([]Instruction, len(rows))
	for pc, row := range rows {
		args, _ := row.([]any)
		code[pc], err = decodeInstruction(args, p.Resources, len(rows))
		if err != nil {
			return Endpoint{}, fmt.Errorf("%s: IR instruction %d: %w", path, pc, err)
		}
	}
	if err := tree.checkImage(code); err != nil {
		return Endpoint{}, fmt.Errorf("%s: %w", path, err)
	}
	return Endpoint{Program: p, Source: source, Image: code, tree: tree, out: out}, nil
}

// Elaborate reuses the checked source tree retained while admitting an image.
func (e Endpoint) Elaborate() (*Tree, BranchResult, error) {
	if e.tree != nil {
		return e.tree, e.out, nil
	}
	return Elaborate(e.Program)
}

func (e Endpoint) Graph(tree *Tree) []Instruction {
	if e.Image != nil {
		return e.Image
	}
	return tree.Lower()
}

// PortableGraph keeps supplied addresses or shares equal source continuations
// when selecting a layout for export and host-driven targets.
func (e Endpoint) PortableGraph(tree *Tree) []Instruction {
	if e.Image != nil {
		return e.Image
	}
	return tree.Compact()
}

func closedValue(arg any) (Value, bool) {
	if arg == nil {
		return Value{Type: Unit}, true
	}
	b, ok := arg.(bool)
	return Value{Type: Bool, Bool: b}, ok
}

func indexArg(arg any, size int) (int, bool) {
	n, ok := arg.(json.Number)
	if !ok {
		return 0, false
	}
	i, err := strconv.Atoi(n.String())
	return i, err == nil && i >= 0 && i < size
}

func decodeInstruction(args []any, resources []Resource, size int) (Instruction, error) {
	if len(args) < 2 || len(args) > 3 {
		return Instruction{}, fmt.Errorf("expected an instruction tuple")
	}
	op, _ := args[0].(string)
	i := Instruction{Kind: "action", Action: Action{Kind: op}}
	valid := false
	switch op {
	case "return":
		v, ok := closedValue(args[1])
		if ok && len(args) == 2 {
			return Instruction{Kind: "return", Value: v}, nil
		}
	case "branch":
		i = Instruction{Kind: "receive", Action: Action{Kind: "recv", Payload: Bool}}
		i.Next, valid = indexArg(args[1], size)
		if valid && len(args) == 3 {
			i.No, valid = indexArg(args[2], size)
			if valid {
				return i, nil
			}
		}
	case "send":
		i.Action.Value, valid = closedValue(args[1])
	case "recv":
		ty, _ := args[1].(string)
		i.Action.Payload = Type(ty)
		valid = i.Action.Payload == Unit || i.Action.Payload == Bool
	case "release":
		i.Action.Resource, valid = indexArg(args[1], len(resources))
	case "close":
		if len(args) == 2 {
			i.Next, valid = indexArg(args[1], size)
			if valid {
				return i, nil
			}
		}
	}
	if (op == "send" || op == "recv" || op == "release") && valid && len(args) == 3 {
		i.Next, valid = indexArg(args[2], size)
		if valid {
			return i, nil
		}
	}
	return Instruction{}, fmt.Errorf("invalid %q operands or successor", op)
}

func operation(i Instruction) Instruction {
	a := i.Action
	return Instruction{Kind: i.Kind, Value: i.Value, Action: Action{Kind: a.Kind, Payload: a.Payload, Value: a.Value, Resource: a.Resource}}
}

func (t *Tree) instruction() Instruction {
	return operation(Instruction{Kind: t.Kind, Value: t.Value, Action: t.Action})
}

// checkImage follows finite source paths, including both possible Boolean replies.
func (t *Tree) checkImage(code []Instruction) error {
	reached := make([]bool, len(code))
	type visitKey struct {
		tree *Tree
		pc   int
	}
	checked := make(map[visitKey]bool)
	var visit func(*Tree, int) error
	visit = func(t *Tree, pc int) error {
		key := visitKey{t, pc}
		if checked[key] {
			return nil
		}
		i := code[pc]
		if operation(i) != t.instruction() {
			return fmt.Errorf("IR instruction %d differs from the source", pc)
		}
		reached[pc] = true
		checked[key] = true
		if t.Next != nil {
			if err := visit(t.Next, i.Next); err != nil {
				return err
			}
		}
		if t.No != nil {
			return visit(t.No, i.No)
		}
		return nil
	}
	if err := visit(t, 0); err != nil {
		return err
	}
	if pc := slices.Index(reached, false); pc >= 0 {
		return fmt.Errorf("IR instruction %d is unreachable", pc)
	}
	return nil
}

// Compact shares equal closed continuations. Entry stays at zero.
func (t *Tree) Compact() []Instruction {
	seen := make(map[Instruction]int)
	visited := make(map[*Tree]int)
	var code []Instruction
	var intern func(*Tree) int
	intern = func(t *Tree) int {
		if pc, ok := visited[t]; ok {
			return pc
		}
		i := t.instruction()
		if t.No != nil {
			i.No = intern(t.No)
		}
		if t.Next != nil {
			if t.Next == t.No {
				i.Next = i.No
			} else {
				i.Next = intern(t.Next)
			}
		}
		if pc, ok := seen[i]; ok {
			visited[t] = pc
			return pc
		}
		seen[i] = len(code)
		visited[t] = len(code)
		code = append(code, i)
		return len(code) - 1
	}
	intern(t)
	slices.Reverse(code)
	for pc, i := range code {
		if i.Kind != "return" {
			code[pc].Next = len(code) - 1 - i.Next
		}
		if i.Kind == "receive" {
			code[pc].No = len(code) - 1 - i.No
		}
	}
	return code
}

func wireValue(v Value) any {
	if v.Type == Unit {
		return nil
	}
	return v.Bool
}

func (i Instruction) tuple() []any {
	switch i.Kind {
	case "return":
		return []any{"return", wireValue(i.Value)}
	case "receive":
		return []any{"branch", i.Next, i.No}
	}
	switch a := i.Action; a.Kind {
	case "send":
		return []any{"send", wireValue(a.Value), i.Next}
	case "recv":
		return []any{"recv", a.Payload, i.Next}
	case "release":
		return []any{"release", a.Resource, i.Next}
	default:
		return []any{"close", i.Next}
	}
}

// EncodeImage uses one tuple per line so graph addresses are easy to inspect.
func EncodeImage(source string, code []Instruction) []byte {
	var b bytes.Buffer
	witness, _ := json.Marshal(source)
	fmt.Fprintf(&b, "[\n  %q,\n  %s,\n  [\n", imageFormat, witness)
	for pc, i := range code {
		row, _ := json.Marshal(i.tuple())
		if pc > 0 {
			b.WriteString(",\n")
		}
		fmt.Fprintf(&b, "    %s", row)
	}
	b.WriteString("\n  ]\n]\n")
	return b.Bytes()
}

// SameGraph compares addresses and observable instructions from independent decoders.
func SameGraph(a, b []Instruction) bool {
	return slices.EqualFunc(a, b, func(x, y Instruction) bool {
		return x.Next == y.Next && x.No == y.No && operation(x) == operation(y)
	})
}
