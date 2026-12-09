// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"strings"
)

type pureKind string

const (
	pureTerm pureKind = "term"
	pureType pureKind = "type"
)

// Only these constructors enter the Lean certificate. The Lean reader checks
// their wire encoding against the actual input independently.
var pureConstructors = map[string]struct {
	kind pureKind
	lean string
	args []pureKind
}{
	"arr":  {pureType, "arr", []pureKind{pureType, pureType}},
	"all":  {pureType, "all", []pureKind{pureType}},
	"lam":  {pureTerm, "lam", []pureKind{pureType, pureTerm}},
	"rec":  {pureTerm, "recFun", []pureKind{pureType, pureType, pureTerm}},
	"app":  {pureTerm, "app", []pureKind{pureTerm, pureTerm}},
	"tabs": {pureTerm, "tabs", []pureKind{pureTerm}},
	"inst": {pureTerm, "inst", []pureKind{pureTerm, pureType}},
}

func writePure(b *strings.Builder, node any, kind pureKind) error {
	switch v := node.(type) {
	case json.Number:
		for _, digit := range v.String() {
			if digit < '0' || digit > '9' {
				return fmt.Errorf("invalid %s variable index %s", kind, v)
			}
		}
		fmt.Fprintf(b, "(.var %s)", v)
		return nil
	case string:
		if (kind == pureType && v == "Unit") || (kind == pureTerm && v == "()") {
			b.WriteString(".unit")
			return nil
		}
	case []any:
		if len(v) == 0 {
			break
		}
		tag, _ := v[0].(string)
		op, ok := pureConstructors[tag]
		if !ok || op.kind != kind || len(v) != len(op.args)+1 {
			return fmt.Errorf("invalid %s constructor or arity %q", kind, tag)
		}
		fmt.Fprintf(b, "(.%s", op.lean)
		for i, next := range op.args {
			b.WriteByte(' ')
			if err := writePure(b, v[i+1], next); err != nil {
				return fmt.Errorf("%s operand %d: %w", tag, i+1, err)
			}
		}
		b.WriteByte(')')
		return nil
	}
	return fmt.Errorf("expected a pure %s constructor or variable", kind)
}

// PureCertificate produces a replayable proof against the original bytes.
// The renderer can obtain the erased expression only from a successful probe.
func PureCertificate(input []byte, fuel uint64) (string, error) {
	return SpecializationCertificate(input, fuel, false)
}

// SpecializationCertificate checks a closed utility or an open role body.
// A prefix query observes the role body's current requests at the given fuel.
func SpecializationCertificate(input []byte, fuel uint64, prefixOnly bool) (string, error) {
	mode := expressionOutput
	if prefixOnly {
		mode = prefixOutput
	}
	return utilityCertificate(input, fuel, mode, nil)
}

// ProfileCertificate measures obtaining a pure callback and invoking it once.
func ProfileCertificate(input []byte, fuel uint64) (string, error) {
	return utilityCertificate(input, fuel, profileOutput, nil)
}

type utilityOutput uint8

const (
	expressionOutput utilityOutput = iota
	prefixOutput
	profileOutput
	nativeOutput
	bindingOutput
)

const wasmLayoutProof = `theorem wasmLayout {bytes : ByteArray} (image : Koto.UtilityTarget.render "wasm" calls = .ok bytes) :
    Koto.UtilityBytes.read bytes = some ((Koto.UtilityTarget.bindings calls).length, Koto.UtilityTarget.instructions calls) :=
  Koto.UtilityBytes.read_render image
#print axioms wasmLayout
`

// UtilityTargetCertificate replays the source before rendering native calls.
func UtilityTargetCertificate(input []byte, fuel uint64) (string, error) {
	return utilityCertificate(input, fuel, nativeOutput, nil)
}

// UtilityBindingCertificate checks the static imports of an existing module
// against the role sequence derived from the supplied source.
func UtilityBindingCertificate(input, wasm []byte, fuel uint64) (string, error) {
	return utilityCertificate(input, fuel, bindingOutput, wasm)
}

// IsUtilityImage reads the format tag. Admission still checks the whole document.
func IsUtilityImage(input []byte) bool {
	dec := json.NewDecoder(bytes.NewReader(input))
	open, err := dec.Token()
	if err != nil || open != json.Delim('[') {
		return false
	}
	tag, err := dec.Token()
	return err == nil && (tag == "koto/roles/1" || tag == "koto/pure/1")
}

func utilityCertificate(input []byte, fuel uint64, mode utilityOutput, wasm []byte) (string, error) {
	dec := json.NewDecoder(bytes.NewReader(input))
	dec.UseNumber()
	var row []any
	if err := dec.Decode(&row); err != nil {
		return "", fmt.Errorf("read pure IR: %w", err)
	}
	if err := dec.Decode(new(any)); !errors.Is(err, io.EOF) {
		return "", fmt.Errorf("expected exactly one pure IR document")
	}
	if len(row) == 3 && row[0] == "koto/roles/1" {
		if mode == profileOutput {
			return "", fmt.Errorf("-profile requires a koto/pure/1 utility")
		}
		return roleCertificate(input, row[1], row[2], fuel, mode, wasm)
	}
	if len(row) != 2 || row[0] != "koto/pure/1" {
		return "", fmt.Errorf("expected a koto/pure/1 utility or a koto/roles/1 role body")
	}
	if mode == prefixOutput {
		return "", fmt.Errorf("-prefix requires a koto/roles/1 role body")
	}
	var b strings.Builder
	module, renderer := "Proof.PureImage", "render"
	if mode == profileOutput {
		renderer = "renderProfile"
	} else if mode == nativeOutput {
		module, renderer = "Proof.UtilityBytes", "Koto.UtilityTarget.replayIdentity"
	} else if mode == bindingOutput {
		module = "Proof.UtilityBinding"
	}
	fmt.Fprintf(&b, "import %s\nopen Koto.RecursiveFunctions.Usage\nopen Koto.RecursiveFunctions.Usage.Identity\nnamespace Koto.PureCertificate\n", module)
	b.WriteString("def program : Source := ")
	if err := writePure(&b, row[1], pureTerm); err != nil {
		return "", err
	}
	fmt.Fprintf(&b, "\ndef fuel : Nat := %d\n", fuel)
	b.WriteString("theorem admitted : (specialization program fuel).isSome = true := by decide +kernel\n")
	b.WriteString("theorem meaning : Specialized program ((specialization program fuel).get admitted) := checked_result program fuel admitted\n#print axioms meaning\n")
	if mode == profileOutput {
		b.WriteString("theorem costs : Charges program.raw (callProfile program fuel admitted) := checked_profile program fuel admitted\n#print axioms costs\n")
	}
	if mode == nativeOutput || mode == bindingOutput {
		b.WriteString("def calls : List String := []\n")
		if mode == bindingOutput {
			return finishBinding(&b, "Koto.PureCertificate", "Identity", "program", input, wasm), nil
		}
		b.WriteString(wasmLayoutProof)
	}
	b.WriteString("end Koto.PureCertificate\n")
	fmt.Fprintf(&b, "open Koto.PureCertificate\ndef main (args : List String) : IO UInt32 := %s ", renderer)
	WriteSourceBytes(&b, string(input))
	b.WriteString(" program fuel admitted args\n")
	return b.String(), nil
}

func roleCertificate(input []byte, bindings, body any, fuel uint64, mode utilityOutput, wasm []byte) (string, error) {
	roles, ok := bindings.([]any)
	if !ok {
		return "", fmt.Errorf("role bindings must be an array of names")
	}
	var b strings.Builder
	module := "Proof.RoleImage"
	if mode == nativeOutput {
		module = "Proof.UtilityBytes"
	} else if mode == bindingOutput {
		module = "Proof.UtilityBinding"
	}
	fmt.Fprintf(&b, "import %s\nopen Koto.RecursiveFunctions.Usage\nopen Koto.RecursiveFunctions.Usage.Roles\nnamespace Koto.RoleCertificate\n", module)
	b.WriteString("def names : List String := [")
	for i, binding := range roles {
		name, ok := binding.(string)
		if !ok {
			return "", fmt.Errorf("role binding %d must be a string", i)
		}
		if i != 0 {
			b.WriteString(", ")
		}
		WriteLeanString(&b, name)
	}
	b.WriteString("]\ndef program : Source := ")
	if err := writePure(&b, body, pureTerm); err != nil {
		return "", err
	}
	fmt.Fprintf(&b, "\ndef fuel : Nat := %d\ndef prefixOnly : Bool := %t\n", fuel, mode == prefixOutput)
	b.WriteString("theorem accepted : admitted names program fuel prefixOnly = true := by decide +kernel\n")
	b.WriteString("theorem meaning : Contract names program fuel prefixOnly := checked accepted\n#print axioms meaning\n")
	renderer, arguments := "render", " names program fuel prefixOnly accepted args\n"
	if mode == nativeOutput || mode == bindingOutput {
		b.WriteString("open Koto.UtilityTarget\ndef calls := protocol names program fuel\n")
		if mode == bindingOutput {
			return finishBinding(&b, "Koto.RoleCertificate", "Roles", "names program", input, wasm), nil
		}
		b.WriteString("theorem layout : (instructions calls).map (fun i => (bindings calls)[i]?) = calls.map some := decode calls\n#print axioms layout\n")
		b.WriteString(wasmLayoutProof)
		renderer, arguments = "Koto.UtilityTarget.replayRoles", " names program fuel accepted args\n"
	}
	fmt.Fprintf(&b, "end Koto.RoleCertificate\nopen Koto.RoleCertificate\ndef main (args : List String) : IO UInt32 := %s ", renderer)
	WriteSourceBytes(&b, string(input))
	b.WriteString(arguments)
	return b.String(), nil
}

func finishBinding(b *strings.Builder, namespace, reader, program string, source, wasm []byte) string {
	b.WriteString("open Koto.UtilityBinding\ndef moduleBytes : ByteArray := ")
	WriteSourceBytes(b, string(wasm))
	b.WriteString(`
def result := infer moduleBytes calls
theorem compatible : result.isSome = true := by
  first | decide +kernel | fail "the module does not admit a static binding for this source protocol"
def table : Table := result.get compatible
theorem binding : Realizes moduleBytes calls table :=
  inferred_realizes (Option.some_get compatible).symm
theorem allBindings (t : Table) : Realizes moduleBytes calls t ↔ Extends table t :=
  bindings_iff (Option.some_get compatible).symm t
#print axioms binding
#print axioms allBindings
`)
	fmt.Fprintf(b, "end %s\nopen %s\ndef main (args : List String) : IO UInt32 :=\n  Koto.UtilityBinding.replay moduleBytes table (fun path => %s.checkSource path ", namespace, namespace, reader)
	WriteSourceBytes(b, string(source))
	fmt.Fprintf(b, " %s) args\n", program)
	return b.String()
}
