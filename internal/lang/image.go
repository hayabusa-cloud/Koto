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

	"code.hybscloud.com/koto/internal/jsoninput"
)

const imageFormat = "koto/ir/1"

// Endpoint carries a checked graph when the input is a portable image.
type Endpoint struct {
	Program
	Source string
	Image  []Instruction
	path   string // diagnostic location, outside the image and its proof
	tree   *Tree
	out    BranchResult
}

// Only standard input needs content detection. Koto source cannot start
// with a JSON array, and a named image always has the .kir extension.
func isImage(path string, data []byte) bool {
	return filepath.Ext(path) == ".kir" ||
		path == "-" && bytes.HasPrefix(bytes.TrimLeft(data, " \t\r\n"), []byte("["))
}

// imageHeader reads only the format tag. The selected reader checks the
// complete image before accepting it.
func imageHeader(data []byte) (string, *json.Decoder) {
	d := json.NewDecoder(bytes.NewReader(data))
	open, err := d.Token()
	var tag string
	if err != nil || open != json.Delim('[') || d.Decode(&tag) != nil {
		return "", nil
	}
	return tag, d
}

// Finite endpoints and recurring roles share one image format. The first
// source token determines which checker must validate the saved rows.
type endpointSource struct {
	path   string
	source string
	input  *parser
	rows   []any // nil for plain source
}

func openEndpoint(path string, data []byte) (endpointSource, error) {
	s := endpointSource{path: path}
	if isImage(path, data) {
		var err error
		s.source, s.rows, err = imageParts(path, data)
		if err != nil {
			return endpointSource{}, err
		}
	} else {
		s.source = string(data)
	}
	s.input = newParser(path, strings.NewReader(s.source))
	return s, nil
}

// ReadProgram reads a finite endpoint or a recurring role. A role supplies
// its own graph, even when the input is plain source.
func ReadProgram(path string, data []byte) (Endpoint, *Role, error) {
	s, err := openEndpoint(path, data)
	if err != nil {
		return Endpoint{}, nil, err
	}
	if s.input.text != "role" {
		e, err := s.finite()
		return e, nil, err
	}
	r, err := s.role()
	if err != nil {
		return Endpoint{}, nil, err
	}
	e := Endpoint{Program: r.Program, Source: r.Source}
	if r.Image {
		e.Image = r.Code
	}
	return e, r, nil
}

// ReadEndpoint reads a finite endpoint from source or a checked image.
func ReadEndpoint(path string, data []byte) (Endpoint, error) {
	s, err := openEndpoint(path, data)
	if err != nil {
		return Endpoint{}, err
	}
	return s.finite()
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
	// encoding/json also substitutes U+FFFD for unpaired surrogate escapes.
	// Only a source containing that character needs a strict second look.
	if strings.ContainsRune(source, utf8.RuneError) {
		if err := jsoninput.Check(bytes.NewReader(data)); err != nil {
			return "", nil, fmt.Errorf("%s: invalid IR: %w", path, err)
		}
	}
	return source, rows, nil
}

func (s endpointSource) finite() (Endpoint, error) {
	p, err := parseFinite(s.input)
	if s.rows == nil {
		return Endpoint{Program: p, Source: s.source, path: s.path}, err
	}
	if err != nil {
		return Endpoint{}, err
	}
	tree, out, err := p.elaborate()
	if err != nil {
		return Endpoint{}, err
	}
	code := make([]Instruction, len(s.rows))
	for pc, row := range s.rows {
		args, _ := row.([]any)
		code[pc], err = decodeInstruction(args, p.Resources, len(s.rows))
		if err != nil {
			return Endpoint{}, fmt.Errorf("%s: IR instruction %d: %w", s.path, pc, err)
		}
	}
	if err := tree.checkImage(code); err != nil {
		return Endpoint{}, fmt.Errorf("%s: %w", s.path, err)
	}
	return Endpoint{Program: p, Source: s.source, Image: code, path: s.path, tree: tree, out: out}, nil
}

// Check keeps straight-line source in action order. Branches and installed
// images use a tree, even when a particular image has only one path.
func (e Endpoint) Check() (*Tree, BranchResult, error) {
	if e.Image != nil || e.extended() {
		return e.Elaborate()
	}
	out, err := e.ResidualAfter(e.Actions)
	return nil, BranchResult{Type: e.Result.Type, Residual: out}, err
}

// Elaborate always supplies a tree, reusing the one checked at image admission.
func (e Endpoint) Elaborate() (*Tree, BranchResult, error) {
	if e.tree != nil {
		return e.tree, e.out, nil
	}
	return e.Program.elaborate()
}

// Graph is the address space for checking, compiling, tracing and changing
// a finite endpoint. Straight-line source keeps its action indices. An
// installed image always supplies its own addresses.
func (e Endpoint) Graph(tree *Tree) []Instruction {
	if e.Image != nil || tree == nil {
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

// Offer identifies a closed action within one endpoint. Source locations
// and local bindings do not distinguish what the host is asked to do.
func (a Action) Offer() Action {
	return Action{Kind: a.Kind, Payload: a.Payload, Value: a.Value, Resource: a.Resource}
}

func operation(i Instruction) Instruction {
	return Instruction{Kind: i.Kind, Value: i.Value, Action: i.Action.Offer()}
}

func (t *Tree) instruction() Instruction {
	return operation(Instruction{Kind: t.Kind, Value: t.Value, Action: t.Action})
}

// DistinctInstructions keeps a branch and a plain receive separate, as
// required to represent the same specialized program.
func DistinctInstructions(code []Instruction) bool {
	return distinctRows(code, operation)
}

// DistinctRows compares offers. An ignored reply and a branch with equal
// destinations offer the same receive. Lean rechecks both criteria.
func DistinctRows(code []Instruction) bool {
	return distinctRows(code, offered)
}

func distinctRows(code []Instruction, key func(Instruction) Instruction) bool {
	seen := make(map[Instruction]struct{}, len(code))
	for _, i := range code {
		op := key(i)
		op.Next, op.No = i.Next, i.Next
		if i.Kind == "receive" {
			op.No = i.No
		}
		if _, exists := seen[op]; exists {
			return false
		}
		seen[op] = struct{}{}
	}
	return true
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

// DescribeOffer names a closed instruction, independent of its address.
// A receive has no value until the host supplies one.
func (p Program) DescribeOffer(i Instruction) string {
	value := func(v Value) string {
		if v.Type == Unit {
			return "()"
		}
		return strconv.FormatBool(v.Bool)
	}
	if i.Kind == "return" {
		return "return " + value(i.Value)
	}
	switch a := i.Action; a.Kind {
	case "send":
		return "send " + value(a.Value)
	case "recv":
		return "recv " + string(a.Payload)
	case "release":
		return "release " + p.Resources[a.Resource].Name
	default:
		return a.Kind
	}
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

func sameInstruction(x, y Instruction) bool {
	return x.Next == y.Next && x.No == y.No && operation(x) == operation(y)
}

// SameGraph compares addresses and observable instructions from independent decoders.
func SameGraph(a, b []Instruction) bool {
	return slices.EqualFunc(a, b, sameInstruction)
}
