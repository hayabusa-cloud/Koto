// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"bytes"
	_ "embed"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

//go:embed native/owner.go.txt
var ownerSource string

//go:embed native/worker.go.txt
var workerSource string

//go:embed native/connection.go.txt
var connectionSource string

//go:embed native/settle.go.txt
var settleSource string

//go:embed native/retry.go.txt
var retrySource string

//go:embed native/command.go.txt
var commandSource string

//go:embed native/service.go.txt
var serviceSource string

//go:embed native/open.go.txt
var openSource string

//go:embed native/entry.go.txt
var entrySource string

//go:embed native/framed.go.txt
var framedSource string

//go:embed native/stream.go.txt
var streamSource string

//go:embed native/buffer.go.txt
var bufferSource string

type nativeCall struct {
	name string
	args []int
}

func (b Binding) portCall(pc int, op lang.Port, rank string) string {
	if b.native == nil {
		return b.Methods[op.Key()] + "(" + rank + ")"
	}
	c := b.native[pc]
	var args []string
	for _, n := range c.args {
		args = append(args, strconv.Itoa(n))
	}
	if rank != "" {
		args = append(args, rank)
	}
	return c.name + "(" + strings.Join(args, ",") + ")"
}

type nativePlan struct {
	calls            []nativeCall
	sends, cells     int
	in, out          []int
	records, outputs int
}

// Each ordinary send and each transfer has its own receipt. A buffer
// with one send and no other uses can be the provider's draft itself.
func specialize(p *lang.Protocol, peers []int, count int) (nativePlan, error) {
	n := nativePlan{calls: make([]nativeCall, len(p.Code)), in: make([]int, count), out: make([]int, count)}
	if len(peers) == 0 {
		return n, fmt.Errorf("native role requires a peer")
	}
	soleUse := map[lang.Slot]string{}
	cells := make(map[lang.Slot]int)
	// An input is live before the first poll. It has no acquisition
	// that could have reserved a provider draft for a lone send.
	for _, slot := range p.Inputs {
		if slot.Kind != "buffer" {
			return n, fmt.Errorf("native input %s requires a host binding for %s", slot.Name, slot.Kind)
		}
		soleUse[slot] = "input"
		cells[slot] = n.cells
		n.cells++
	}
	for _, op := range p.Code {
		if op.Slot.Name == "" {
			continue
		}
		if op.Slot.Kind != "buffer" {
			return n, fmt.Errorf("native %s requires a host binding for %s", op.Key(), op.Slot.Kind)
		}
		if op.Op != "acquire" && op.Op != "release" {
			if soleUse[op.Slot] == "" {
				soleUse[op.Slot] = op.Op
			} else {
				soleUse[op.Slot] = "shared"
			}
		}
	}
	direct := map[lang.Slot]nativeCall{}
	// A cell belongs to the role only between introduction and a
	// successful release or delegation. The latter's receipt lives on
	// independently. Resolve reuse here so retries keep literal addresses.
	var free []int
	for k, op := range p.Code {
		cell := -1
		if op.Slot.Name != "" && soleUse[op.Slot] != "send" {
			if op.Op == "acquire" || op.Op == "accept" {
				if last := len(free) - 1; last >= 0 {
					cells[op.Slot], free = free[last], free[:last]
				} else {
					cells[op.Slot] = n.cells
					n.cells++
				}
			}
			cell = cells[op.Slot]
			if op.Op == "release" || op.Op == "delegate" {
				free = append(free, cell)
				delete(cells, op.Slot)
			}
		}
		switch op.Op {
		case "recv", "send", "accept", "delegate":
			if len(peers) == 0 || peers[0] < 0 || peers[0] >= count {
				return n, fmt.Errorf("missing native peer at %d", k)
			}
			i := peers[0]
			peers = peers[1:]
			if op.Op == "recv" || op.Op == "accept" {
				switch {
				case op.Op == "accept":
					n.calls[k] = nativeCall{"take", []int{i, cell}}
				case cell >= 0:
					n.calls[k] = nativeCall{"readInto", []int{i, cell}}
				default:
					n.calls[k] = nativeCall{"read", []int{i}}
				}
				n.in[i]++
				continue
			}
			call := nativeCall{"send", []int{i, n.sends}}
			if cell >= 0 {
				call.name = "sendFrom"
				if op.Op == "delegate" {
					call.name = "give"
				}
				call.args = append(call.args, cell)
			} else if op.Slot.Name != "" {
				direct[op.Slot] = call
			}
			n.calls[k] = call
			n.out[i]++
			n.sends++
		case "acquire", "release":
			if cell >= 0 {
				name := "create"
				if op.Op == "release" {
					name = "dropCell"
				}
				n.calls[k] = nativeCall{name, []int{cell}}
			}
		case "close":
			n.calls[k] = nativeCall{name: "end"}
		case "return":
			n.calls[k] = nativeCall{name: "ret"}
		default:
			return n, fmt.Errorf("no native implementation of %s", op.Key())
		}
	}
	if len(peers) != 0 {
		return n, fmt.Errorf("unexpected native peers")
	}
	for k, op := range p.Code {
		if (op.Op == "acquire" || op.Op == "release") && n.calls[k].name == "" {
			c := direct[op.Slot]
			if op.Op == "acquire" {
				n.calls[k] = nativeCall{"borrow", c.args}
			} else {
				n.calls[k] = nativeCall{"release", c.args[1:]}
			}
		}
	}
	// Provision the high water mark, including one possible retry of
	// each answer. A release credits only the original. The shared pool
	// need not cover simultaneous maxima that occur at different cuts.
	live, total := make([]int, count), 0
	n.records = 1 // minimum table size of either provider
	for k, call := range n.calls {
		borrowed, reserved := direct[p.Code[k].Slot]
		var peer, delta int
		switch call.name {
		case "borrow", "give":
			peer, delta = call.args[0], 1
		case "send", "sendFrom":
			peer, delta = call.args[0], 2
			if reserved {
				delta--
			}
		case "release":
			peer, delta = borrowed.args[0], -1
		default:
			continue
		}
		live[peer] += delta
		total += delta
		n.records = max(n.records, live[peer])
		n.outputs = max(n.outputs, total)
	}
	return n, nil
}

// Read the numerical arguments of actual Go calls. RecognizePort separately
// requires each call to occupy the right place in its case and recovers the
// rank argument. Lean then checks the literals against the linked projection.
func readNative(code []byte) ([]nativeCall, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "role.go", code, 0)
	if err != nil {
		return nil, err
	}
	var calls []nativeCall
	ast.Inspect(f, func(n ast.Node) bool {
		if err != nil {
			return false
		}
		x, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		s, ok := x.Fun.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		id, ok := s.X.(*ast.Ident)
		if !ok || id.Name != "host" {
			return true
		}
		c := nativeCall{name: s.Sel.Name}
		args := x.Args
		switch c.name {
		case "send", "sendFrom":
			want := 3
			if c.name == "sendFrom" {
				want++
			}
			if len(args) != want {
				err = fmt.Errorf("expected %d native send indices and a rank", want-1)
				return false
			}
			args = args[:want-1]
		case "read", "borrow", "end", "release", "take", "give", "create", "readInto", "dropCell":
		default:
			err = fmt.Errorf("unexpected native operation %s", c.name)
			return false
		}
		for _, arg := range args {
			v, ok := natural(arg)
			if !ok {
				err = fmt.Errorf("expected a static native index")
				return false
			}
			c.args = append(c.args, int(v))
		}
		calls = append(calls, c)
		return false
	})
	return append(calls, nativeCall{name: "ret"}), err
}

func nativeOperands(machine []byte, p *lang.Protocol, b Binding) ([]*lang.Word, string, error) {
	machine, err := expandShared(machine, p)
	if err != nil {
		return nil, "", err
	}
	calls, err := readNative(machine)
	if err != nil {
		return nil, "", err
	}
	if len(calls) != len(p.Code) {
		return nil, "", fmt.Errorf("native host call count differs")
	}
	b.native = calls
	words, err := RecognizePort(machine, p, b)
	if err != nil {
		return nil, "", err
	}
	var lean []string
	for _, c := range calls {
		name := c.name
		if name == "end" {
			name = "close"
		}
		for _, n := range c.args {
			name += " " + strconv.Itoa(n)
		}
		lean = append(lean, "."+name)
	}
	return words, "[" + strings.Join(lean, ",") + "]", nil
}

// Each resident owns one input reservation and a separate control
// reservation. Framed assembly can also hold a message across polls.
// The proof companion independently renders these fields from the plan.
func nativePolicy(residents, outputs int, framed bool) string {
	return recordPolicy(residents, outputs, 1, 2, framed)
}

func recordPolicy(residents, outputs, capacity, envelope int, framed bool) string {
	inputBlocks, messages, header, spans := 1, 0, 0, capacity
	if framed {
		inputBlocks, messages, header, spans = envelope, residents, 8, capacity+1
	}
	blocks := residents*inputBlocks + outputs*capacity
	return fmt.Sprintf(`urex.PolicyOptions[int]{
		Residents: %d, Outbound: %d, Inbound: %d,
		Reservations: %d, ControlReservations: %d,
		Budget: urex.Resources{
			Bytes: %d, Blocks: %d,
			Records: %d, Receipts: %d, Waiters: %d,
			Spans: %d, Requests: %d,
		},
		ControlReserve: urex.Resources{Requests: %d},
	}`, residents, residents, residents, 2*residents+messages+outputs, residents,
		8192*blocks+header*outputs, blocks, messages+outputs, outputs, messages,
		spans*outputs+inputBlocks*messages, 4*residents, 2*residents)
}

func resident(source, step, budget, options string) string {
	worker := strings.Replace(workerSource, "// @step", step, 1)
	connect := strings.Replace(connectionSource, "urex.PolicyOptions[int]{}", budget, 1)
	connect = strings.Replace(connect, "/*options*/", options, 1)
	return strings.NewReplacer(
		"// @worker", strings.TrimSpace(worker),
		"// @connection", strings.TrimSpace(connect),
		"// @settle", strings.TrimSpace(settleSource),
	).Replace(source)
}

// CheckPackage applies the same naming rule to portable and native libraries.
func CheckPackage(name string) error {
	if name == "documentation" {
		return fmt.Errorf("Go ignores files in package %q\n  Choose another name with -package", name)
	}
	if name == "main" || !validBindingName(name) {
		return fmt.Errorf("expected an importable Go package name")
	}
	return nil
}

// Native emits a command or service. The provider is a concrete type throughout
// the hot path, and the source contains no connection or transport choices.
func Native(p *lang.Protocol, peers []int, names []string, role int, provider, pkg string) ([]byte, string, error) {
	var transport string
	switch provider {
	case "framed":
		transport = framedSource
	case "stream":
		transport = streamSource
	default:
		return nil, "", fmt.Errorf("expected -transport framed or stream")
	}
	plan, err := specialize(p, peers, len(names))
	if err != nil {
		return nil, "", err
	}
	if len(p.Inputs) > 0 && pkg == "" {
		return nil, "", fmt.Errorf("initial buffers require -package to receive ownership from the host")
	}
	b := Binding{Package: "main", Host: "owner", Machine: "machine", native: plan.calls}
	machine, err := GeneratePort(p, b)
	if err != nil {
		return nil, "", err
	}
	words, calls, err := nativeOperands(machine, p, b)
	if err != nil {
		return nil, "", err
	}
	var data strings.Builder
	fmt.Fprintf(&data, "const sends = %d\n", plan.sends)
	residents := 0
	data.WriteString("var lanes = [...]laneSpec{\n")
	for i, name := range names {
		if plan.in[i]+plan.out[i] == 0 {
			continue
		}
		fmt.Fprintf(&data, "%d:{name:%q, inputs:%d},\n", i, name, plan.in[i])
		residents++
	}
	fmt.Fprintf(&data, "}\nconst residents = %d\nconst records = %d\nconst outputs = %d\n", residents, plan.records, plan.outputs)
	_, body, ok := bytes.Cut(machine, []byte("package main\n"))
	if !ok {
		return nil, "", fmt.Errorf("missing machine body")
	}
	owner := resident(ownerSource, "return w.host.cursor.Step(w.host)", nativePolicy(residents, plan.outputs, provider == "framed"), "")
	var api string
	if plan.cells > 0 {
		fields := fmt.Sprintf("type owner struct {\n\tframes [%d]buffer", plan.cells)
		owner = strings.Replace(owner, "type owner struct {", fields, 1) + "\n" + bufferSource
	}
	if pkg == "" {
		owner = strings.Replace(owner, "import (", "import (\n\t\"os\"", 1)
		api = commandSource
	} else {
		if err := CheckPackage(pkg); err != nil {
			return nil, "", err
		}
		owner = strings.Replace(owner, "package main", "package "+pkg, 1)
		open := openSource
		if len(p.Inputs) > 0 {
			owner = strings.Replace(owner, `"code.hybscloud.com/iox"`, "\"code.hybscloud.com/iox\"\n\t\"code.hybscloud.com/koto/custody\"", 1)
			open = fmt.Sprintf(entrySource, role+1, len(p.Inputs))
		}
		api = fmt.Sprintf(serviceSource, open, strings.TrimSpace(retrySource))
	}
	code, err := format.Source([]byte(owner + "\n" + api + "\n" + transport + "\n" + data.String() + string(body)))
	if err != nil {
		return nil, "", err
	}
	deployment, err := nativeDeployment(code)
	if err != nil {
		return nil, "", err
	}
	cert := "theorem accepted : endpoint.valid = true := by decide\n#print axioms accepted\n" + p.OperandCertificate(words) +
		"def nativeCalls : List Native.Call := " + calls + "\n" +
		deployment
	return code, cert, nil
}

// Recover the constant table in the final Go unit. Lean checks the ordinals,
// names, receive counts and pool sizes against the manifest and projection.
func nativeDeployment(code []byte) (string, error) {
	file, err := parser.ParseFile(token.NewFileSet(), "role.go", code, parser.SkipObjectResolution)
	if err != nil {
		return "", err
	}
	values := make(map[string]ast.Expr)
	cells := 0
	for _, decl := range file.Decls {
		if d, ok := decl.(*ast.GenDecl); ok {
			for _, spec := range d.Specs {
				if typ, ok := spec.(*ast.TypeSpec); ok && typ.Name.Name == "owner" {
					owner, ok := typ.Type.(*ast.StructType)
					if !ok {
						return "", fmt.Errorf("expected native owner structure")
					}
					for _, field := range owner.Fields.List {
						if len(field.Names) == 1 && field.Names[0].Name == "frames" {
							bank, ok := field.Type.(*ast.ArrayType)
							if !ok {
								return "", fmt.Errorf("expected native buffer bank")
							}
							n, ok := natural(bank.Len)
							if !ok {
								return "", fmt.Errorf("expected static buffer storage")
							}
							cells = int(n)
						}
					}
				}
				if v, ok := spec.(*ast.ValueSpec); ok && len(v.Names) == 1 && len(v.Values) == 1 {
					values[v.Names[0].Name] = v.Values[0]
				}
			}
		}
	}
	lanes, ok := values["lanes"].(*ast.CompositeLit)
	if !ok {
		return "", fmt.Errorf("missing native lane table")
	}
	var inputs, names []string
	for _, row := range lanes.Elts {
		lane, ok := row.(*ast.KeyValueExpr)
		if !ok {
			return "", fmt.Errorf("expected a keyed native lane")
		}
		i, key := natural(lane.Key)
		entry, ok := lane.Value.(*ast.CompositeLit)
		if !key || !ok || len(entry.Elts) != 2 {
			return "", fmt.Errorf("expected a static native lane")
		}
		fields := make(map[string]ast.Expr)
		for _, field := range entry.Elts {
			if item, ok := field.(*ast.KeyValueExpr); ok {
				if k, ok := item.Key.(*ast.Ident); ok {
					fields[k.Name] = item.Value
				}
			}
		}
		n, count := natural(fields["inputs"])
		lit, ok := fields["name"].(*ast.BasicLit)
		if !count || !ok || lit.Kind != token.STRING {
			return "", fmt.Errorf("missing name or input count for native lane %d", i)
		}
		name, err := strconv.Unquote(lit.Value)
		if err != nil {
			return "", err
		}
		var b strings.Builder
		lang.WriteLeanString(&b, name)
		names = append(names, "some ("+b.String()+")")
		inputs = append(inputs, fmt.Sprintf("(%d,%d)", i, n))
	}
	sends, s := natural(values["sends"])
	records, r := natural(values["records"])
	outputs, o := natural(values["outputs"])
	residents, n := natural(values["residents"])
	if !s || !r || !o || !n || int(residents) != len(inputs) {
		return "", fmt.Errorf("invalid native inventory")
	}
	return fmt.Sprintf(`def provision : List (Nat × Nat) × Nat × Nat × Nat := ([%s],%d,%d,%d)
def frames : Target.Layout := Native.Frames.layout %d nativeCalls endpoint.inputs.length
theorem bufferStorage : (nativeCalls.map Native.Call.cells).foldl max 0 = frames.width := by decide +kernel
#print axioms bufferStorage
theorem connections : provision.1.map (fun x => (files[x.1]?).map Manifest.Input.name) = [%s] := by decide +kernel
#print axioms connections
`, strings.Join(inputs, ","), sends, records, outputs, cells, strings.Join(names, ",")), nil
}
