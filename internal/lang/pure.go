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
	"unicode/utf8"

	"code.hybscloud.com/koto/internal/jsoninput"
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

// SpecializationCertificate checks a closed utility or an open role body.
// A prefix query observes the role body's current requests at the given fuel.
func SpecializationCertificate(input []byte, fuel uint64, prefixOnly bool) (string, error) {
	mode := expressionOutput
	if prefixOnly {
		mode = prefixOutput
	}
	return utilityCertificate(input, fuel, utilityRequest{mode: mode})
}

// ProfileCertificate measures obtaining a pure callback and invoking it once.
func ProfileCertificate(input []byte, fuel uint64) (string, error) {
	return utilityCertificate(input, fuel, utilityRequest{mode: profileOutput})
}

// BudgetCertificate leaves binder selection, type checking and the universal
// input test to Lean. A failed budget still yields a checked report.
func BudgetCertificate(input []byte, fuel uint64) (string, error) {
	row, err := readUtility(input)
	if err != nil {
		return "", err
	}
	if len(row) != 2 || row[0] != "koto/pure/1" {
		return "", fmt.Errorf("-budget requires a koto/pure/1 utility")
	}
	var b strings.Builder
	b.WriteString(`import Proof.BudgetImage
open Koto.RecursiveFunctions.CallbackBudget
namespace Koto.BudgetCertificate
def program : RecursiveFunctions.Usage.Source := `)
	if err := writePure(&b, row[1], pureTerm); err != nil {
		return "", err
	}
	fmt.Fprintf(&b, "\ndef fuel : Nat := %d\n", fuel)
	b.WriteString(`theorem admitted : valid program = true := by
  first | decide +kernel | fail "expected a closed pure utility that passes the type and ownership checks"
theorem meaning : Meaning (expose program []) fuel (result (expose program []) fuel) :=
  certified program fuel admitted
theorem implementation : WorkerClaim (expose program []) fuel := worker program fuel admitted
#print axioms meaning
#print axioms implementation
end Koto.BudgetCertificate
open Koto.BudgetCertificate
def main (args : List String) : IO UInt32 := render `)
	WriteSourceBytes(&b, string(input))
	b.WriteString(" program fuel admitted args\n")
	return b.String(), nil
}

// CycleCertificate derives all finite requests of a recurring role body.
func CycleCertificate(input []byte, fuel uint64) (string, error) {
	return utilityCertificate(input, fuel, utilityRequest{mode: cycleOutput})
}

// GrowthCertificate reads both blocks and optionally compares a previous
// naming of the same role body, without sampling a prefix.
func GrowthCertificate(input, previous []byte) (string, error) {
	return utilityCertificate(input, 0, utilityRequest{mode: growthOutput, previous: previous})
}

// SharedTargetCertificate checks both installations against one role body.
func SharedTargetCertificate(input, previous []byte, block string) (string, error) {
	return utilityCertificate(input, 0, utilityRequest{mode: nativeOutput, block: block, previous: previous})
}

// ResumeBindingCertificate checks every repetition under one static table.
func ResumeBindingCertificate(input, wasm []byte, phase uint64) (string, error) {
	return utilityCertificate(input, 0, utilityRequest{mode: bindingOutput, block: "resume", wasm: wasm, phase: phase})
}

type utilityRequest struct {
	mode           utilityOutput
	block          string
	phase          uint64
	wasm           []byte
	previous       []byte
	routes         []byte
	previousRoutes []byte
}

type utilityOutput uint8

const (
	expressionOutput utilityOutput = iota
	prefixOutput
	profileOutput
	cycleOutput
	growthOutput
	nativeOutput
	bindingOutput
)

const wasmLayoutProof = `theorem wasmLayout {bytes : ByteArray} (image : Koto.UtilityTarget.render "wasm" calls = .ok bytes) :
    Koto.UtilityBytes.read bytes = some ((Koto.UtilityTarget.bindings calls).length, Koto.UtilityTarget.instructions calls) :=
  Koto.UtilityBytes.read_render image
#print axioms wasmLayout
`

// UtilityTargetCertificate replays the source before rendering native calls.
func UtilityTargetCertificate(input []byte, fuel uint64, block string) (string, error) {
	return utilityCertificate(input, fuel, utilityRequest{mode: nativeOutput, block: block})
}

// UtilityBindingCertificate checks the static imports of an existing module
// against the role sequence derived from the supplied source.
func UtilityBindingCertificate(input, wasm []byte, fuel uint64, block string) (string, error) {
	return utilityCertificate(input, fuel, utilityRequest{mode: bindingOutput, block: block, wasm: wasm})
}

// IsUtilityImage recognizes the two utility formats before admission.
func IsUtilityImage(path string, input []byte) bool {
	if !isImage(path, input) {
		return false
	}
	tag, _ := imageHeader(input)
	return tag == "koto/roles/1" || tag == "koto/pure/1"
}

func readUtility(input []byte) ([]any, error) {
	// UseNumber preserves variable and site indices, but the decoder replaces
	// invalid UTF-8 and unpaired escapes with U+FFFD, a valid callback name.
	if !utf8.Valid(input) || bytes.Contains(input, []byte(`\u`)) {
		if err := jsoninput.Check(bytes.NewReader(input)); err != nil {
			return nil, fmt.Errorf("read pure IR: %w", err)
		}
	}
	dec := json.NewDecoder(bytes.NewReader(input))
	dec.UseNumber()
	var row []any
	if err := dec.Decode(&row); err != nil {
		return nil, fmt.Errorf("read pure IR: %w", err)
	}
	if err := dec.Decode(new(any)); !errors.Is(err, io.EOF) {
		return nil, fmt.Errorf("expected exactly one pure IR document")
	}
	return row, nil
}

func utilityCertificate(input []byte, fuel uint64, req utilityRequest) (string, error) {
	mode := req.mode
	row, err := readUtility(input)
	if err != nil {
		return "", err
	}
	if len(row) == 3 && row[0] == "koto/roles/1" {
		if mode == profileOutput {
			return "", fmt.Errorf("-profile requires a koto/pure/1 utility")
		}
		return roleCertificate(input, row[1], row[2], fuel, req)
	}
	if req.block != "" {
		return "", fmt.Errorf("-block requires a koto/roles/1 role body")
	}
	if len(row) != 2 || row[0] != "koto/pure/1" {
		return "", fmt.Errorf("expected a koto/pure/1 utility or a koto/roles/1 role body")
	}
	if mode == prefixOutput {
		return "", fmt.Errorf("-prefix requires a koto/roles/1 role body")
	}
	if mode == cycleOutput {
		return "", fmt.Errorf("-cycle requires a koto/roles/1 role body")
	}
	if mode == growthOutput {
		return "", fmt.Errorf("-growth requires a koto/roles/1 role body")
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
	b.WriteString(pureAdmission)
	b.WriteString("theorem meaning : Specialized program ((specialization program fuel).get admitted) := checked_result program fuel admitted\n#print axioms meaning\n")
	if mode == profileOutput {
		b.WriteString("theorem costs : Charges program.raw (callProfile program fuel admitted) := checked_profile program fuel admitted\n#print axioms costs\n")
	}
	if mode == nativeOutput || mode == bindingOutput {
		b.WriteString("def calls : List String := []\n")
		if mode == bindingOutput {
			return finishBinding(&b, "Koto.PureCertificate", "Identity", "program", input, req), nil
		}
		b.WriteString(wasmLayoutProof)
	}
	b.WriteString("end Koto.PureCertificate\n")
	fmt.Fprintf(&b, "open Koto.PureCertificate\ndef main (args : List String) : IO UInt32 := %s ", renderer)
	WriteSourceBytes(&b, string(input))
	b.WriteString(" program fuel admitted args\n")
	return b.String(), nil
}

func writeRoleNames(b *strings.Builder, ident string, bindings any) error {
	fmt.Fprintf(b, "def %s : List String := ", ident)
	if err := writeBindings(b, bindings); err != nil {
		return err
	}
	b.WriteByte('\n')
	return nil
}

func writeBindings(b *strings.Builder, bindings any) error {
	roles, ok := bindings.([]any)
	if !ok {
		return fmt.Errorf("role bindings must be an array of names")
	}
	b.WriteByte('[')
	for i, binding := range roles {
		name, ok := binding.(string)
		if !ok {
			return fmt.Errorf("role binding %d must be a string", i)
		}
		if i != 0 {
			b.WriteString(", ")
		}
		WriteLeanString(b, name)
	}
	b.WriteByte(']')
	return nil
}

func roleCertificate(input []byte, bindings, body any, fuel uint64, req utilityRequest) (string, error) {
	mode := req.mode
	var b strings.Builder
	module := "Proof.RoleImage"
	if req.routes != nil {
		module = "Proof.RoleGrowthRouteImage"
		if req.previousRoutes != nil {
			module = "Proof.RoleGrowthTransferImage"
		} else if req.wasm != nil {
			module = "Proof.RoleGrowthInstall"
		}
	} else if req.block == "resume" {
		module = "Proof.RoleGrowthResumeTarget"
	} else if req.previous != nil {
		module = "Proof.RoleGrowthShared"
	} else if req.block == "round" {
		module = "Proof.RoleGrowthTarget"
	} else if mode == growthOutput {
		module = "Proof.RoleGrowthImage"
	} else if req.block != "" {
		if req.block != "stem" && req.block != "period" {
			return "", fmt.Errorf("select stem, period, round or resume")
		}
		module = "Proof.RoleCycleTarget"
	} else if mode == cycleOutput {
		module = "Proof.RoleCycleImage"
	} else if mode == nativeOutput {
		module = "Proof.UtilityBytes"
	} else if mode == bindingOutput {
		module = "Proof.UtilityBinding"
	}
	fmt.Fprintf(&b, "import %s\nopen Koto.RecursiveFunctions.Usage\nopen Koto.RecursiveFunctions.Usage.Roles\nnamespace Koto.RoleCertificate\n", module)
	if err := writeRoleNames(&b, "names", bindings); err != nil {
		return "", err
	}
	if req.routes != nil {
		if req.previousRoutes != nil {
			b.WriteString("namespace Previous\n")
			if err := writeRoutes(&b, req.previousRoutes); err != nil {
				return "", fmt.Errorf("previous routes: %w", err)
			}
			b.WriteString("end Previous\n")
		}
		if err := writeRoutes(&b, req.routes); err != nil {
			return "", err
		}
	}
	if req.previous != nil {
		row, err := readUtility(req.previous)
		if err != nil {
			return "", fmt.Errorf("previous role body: %w", err)
		}
		if len(row) != 3 || row[0] != "koto/roles/1" {
			return "", fmt.Errorf("-from requires a koto/roles/1 role body")
		}
		if err := writeRoleNames(&b, "previous", row[1]); err != nil {
			return "", err
		}
	}
	b.WriteString("def program : Source := ")
	if err := writePure(&b, body, pureTerm); err != nil {
		return "", err
	}
	if mode == growthOutput || req.block == "round" || req.block == "resume" {
		return growingRole(&b, input, req), nil
	}
	fmt.Fprintf(&b, "\ndef fuel : Nat := %d\n", fuel)
	renderer, arguments := "render", " names program fuel prefixOnly accepted args\n"
	if mode == cycleOutput || req.block != "" {
		b.WriteString(cycleProof)
		renderer, arguments = "Cycle.render", " names program schedule meaning args\n"
	} else {
		fmt.Fprintf(&b, "def prefixOnly : Bool := %t\n", mode == prefixOutput)
		b.WriteString(roleAdmission)
		b.WriteString("theorem meaning : Contract names program fuel prefixOnly := checked accepted\n#print axioms meaning\n")
	}
	if mode == nativeOutput || mode == bindingOutput {
		b.WriteString("open Koto.UtilityTarget\n")
		if req.block == "" {
			b.WriteString("def calls := protocol names program fuel\n")
			renderer, arguments = "Koto.UtilityTarget.replayRoles", " names program fuel accepted args\n"
		} else {
			fmt.Fprintf(&b, "def part : Cycle.Block := .%s\ndef calls := (Cycle.bind names schedule).block part\n", req.block)
			renderer, arguments = "Cycle.renderBlock", " names program schedule meaning part args\n"
		}
		if mode == bindingOutput {
			return finishBinding(&b, "Koto.RoleCertificate", "Roles", "names program", input, req), nil
		}
		b.WriteString("theorem layout : (instructions calls).map (fun i => (bindings calls)[i]?) = calls.map some := decode calls\n#print axioms layout\n")
		b.WriteString(wasmLayoutProof)
	}
	fmt.Fprintf(&b, "end Koto.RoleCertificate\nopen Koto.RoleCertificate\ndef main (args : List String) : IO UInt32 := %s ", renderer)
	WriteSourceBytes(&b, string(input))
	b.WriteString(arguments)
	return b.String(), nil
}

// Only a failed admission needs a separate check of the interface. The
// diagnostic branches cannot establish admission or authorize a result.
const pureAdmission = `theorem admitted : (specialization program fuel).isSome = true := by
  first
  | decide +kernel
  | first
    | have valid : (do
        let d ← program.elaborate []
        let p ← d.atType scheme
        pure (check emptyScope p.val) : Option Bool) = some true := by decide +kernel
    | fail "expected a closed utility of type forall a. a -> a that passes the ownership check"
    clear valid
    fail "the utility did not return its input within the step allowance"
`

const roleAdmission = `theorem accepted : admitted names program fuel prefixOnly = true := by
  first
  | decide +kernel
  | first
    | have valid : (elaborate names.length program).isSome = true := by decide +kernel
    | fail "the role body does not check at its declared interface"
    clear valid
    fail "the role body did not return within the step allowance"
`

const roleTyping = `theorem typed : (elaborate names.length program).isSome = true := by
  first | decide +kernel | fail "the role body does not check at its declared interface"
`

const cycleProof = roleTyping + `def recurrence := Cycle.search names.length program.raw fuel
theorem found : recurrence.isSome = true := by
  first | decide +kernel | fail "no strict recurrence found within the step allowance"
def schedule := recurrence.get found
theorem meaning : Cycle.Certified program schedule :=
  Cycle.checked typed (Option.some_get found).symm
theorem protocolExact : (Cycle.bind names schedule).graph.source =
    Cycle.requests program.raw (fun i : Fin names.length => names[i.val]) :=
  meaning.protocol
#print axioms meaning
#print axioms protocolExact
`

func growingRole(b *strings.Builder, input []byte, req utilityRequest) string {
	b.WriteByte('\n')
	b.WriteString(roleTyping)
	b.WriteString(`def parsed := Growth.read names.length program.raw
theorem found : parsed.isSome = true := by
  first | decide +kernel | fail "expected a growing role body with an identity seed"
def schedule := parsed.get found
theorem meaning : Growth.Certified program schedule :=
  Growth.checked typed (Option.some_get found).symm
def calls := Growth.bind names schedule
theorem memory {R : String → Type} (reply : ∀ a, R a) :
    FiniteReports names.length program.raw (fun i => names[i.val]) R ↔ calls.commutes :=
  meaning.memory reply
theorem capacity {R : String → Type} (reply : ∀ a, R a) (m : Nat) :
    Growth.Fits names.length program.raw (fun i => names[i.val]) R m ↔
    ∃ d, calls.reports = some d ∧ d ≤ m :=
  meaning.capacity reply m
#print axioms meaning
#print axioms memory
#print axioms capacity
`)
	if req.routes != nil {
		if req.previousRoutes != nil {
			b.WriteString("namespace Previous\n")
			b.WriteString(routeProof)
			b.WriteString("end Previous\n")
		}
		b.WriteString(routeProof)
		if req.previousRoutes != nil {
			return finishTransfer(b, input, req.previousRoutes, req.routes)
		}
		return finishRoutes(b, input, req.routes, req.wasm)
	}
	if req.previous != nil {
		b.WriteString(`theorem arity : previous.length = names.length := by
  first | decide +kernel | fail "rebinding requires the same number of role positions"
def old := Growth.naming previous arity
def next (i : Fin names.length) := names[i.val]
theorem retention : Growth.Transfer program.raw old next
    (schedule.map old).modulus calls.modulus :=
  meaning.rebind old next
`)
	}
	if req.block == "resume" {
		return resumeRole(b, input, req)
	}
	if req.previous != nil {
		b.WriteString(`theorem shared : Growth.Shared (schedule.paired old next) (schedule.map old) calls :=
  schedule.shared old next
#print axioms retention
#print axioms shared
end Koto.RoleCertificate
open Koto.RoleCertificate
def main (args : List String) : IO UInt32 := Growth.renderChange `)
		WriteSourceBytes(b, string(req.previous))
		b.WriteByte(' ')
		WriteSourceBytes(b, string(input))
		b.WriteString(" previous names arity program schedule meaning args\n")
		return b.String()
	}
	renderer := "Growth.render"
	if req.mode == bindingOutput {
		return finishBinding(b, "Koto.RoleCertificate", "Roles", "names program", input, req)
	}
	if req.mode == nativeOutput {
		renderer = "Growth.renderRound"
		b.WriteString(`open Koto.UtilityTarget
theorem layout (i : Nat) :
    (calls.slots.round i).map (fun j => (bindings calls.period)[j]?) = (calls.round i).map some :=
  calls.layout i
theorem wasmLayout {bytes : ByteArray} (image : Growth.native "wasm" calls = .ok bytes) :
    Growth.Wasm.decode bytes = some ((bindings calls.period).length,calls.slots) :=
  Growth.read_native image
#print axioms layout
#print axioms wasmLayout
`)
	}
	fmt.Fprintf(b, "end Koto.RoleCertificate\nopen Koto.RoleCertificate\ndef main (args : List String) : IO UInt32 := %s ", renderer)
	WriteSourceBytes(b, string(input))
	b.WriteString(" names program schedule meaning args\n")
	return b.String()
}

func resumeRole(b *strings.Builder, input []byte, req utilityRequest) string {
	b.WriteString(`open Growth.Resume
theorem periodic : calls.commutes := by
  first | decide +kernel | fail "a noncommuting plan has no repeating resume block"
#print axioms periodic
`)
	if req.mode == bindingOutput {
		fmt.Fprintf(b, "def installation : Growth String × Nat := (calls, %d)\n", req.phase)
		b.WriteString(`theorem phase : installation.2 < calls.modulus := by
  first | decide +kernel | fail "resume phase must be smaller than the number of reports"
#print axioms phase
`)
		return finishBinding(b, "Koto.RoleCertificate", "Roles", "names program", input, req)
	}
	if req.previous == nil {
		b.WriteString(`def prior := calls
theorem layout : Optimal prior calls (span prior calls) :=
  optimal prior calls periodic periodic Iff.rfl
`)
	} else {
		b.WriteString(`def prior := schedule.map old
theorem earlier : prior.commutes := by
  first | decide +kernel | fail "the previous plan has no repeating resume block"
theorem layout : Optimal prior calls (span prior calls) :=
  Growth.Resume.shared schedule old next earlier periodic
#print axioms retention
`)
	}
	b.WriteString(`theorem wasmLayout {bytes : ByteArray} (image : native "wasm" (span prior calls) = .ok bytes) :
    Koto.UtilityBytes.read bytes = some (span prior calls,List.range (span prior calls)) :=
  read_native image
#print axioms layout
#print axioms wasmLayout
end Koto.RoleCertificate
open Koto.RoleCertificate
def main (args : List String) : IO UInt32 := Growth.Resume.render `)
	WriteSourceBytes(b, string(input))
	b.WriteString(" names program schedule meaning ")
	if req.previous == nil {
		b.WriteString("none")
	} else {
		b.WriteString("(some (")
		WriteSourceBytes(b, string(req.previous))
		b.WriteString(", ⟨previous,arity⟩))")
	}
	b.WriteString(" args\n")
	return b.String()
}

func finishBinding(b *strings.Builder, namespace, reader, program string, source []byte, req utilityRequest) string {
	plan := "calls"
	switch req.block {
	case "round":
		b.WriteString("open Koto.UtilityBinding (Table Extends)\nopen Growth.Wasm\n")
	case "resume":
		plan = "installation"
		b.WriteString("open Koto.UtilityBinding (Table Extends)\n")
	default:
		b.WriteString("open Koto.UtilityBinding\n")
	}
	b.WriteString("def moduleBytes : ByteArray := ")
	WriteSourceBytes(b, string(req.wasm))
	fmt.Fprintf(b, `
def result := infer moduleBytes %[1]s
theorem compatible : result.isSome = true := by
  first | decide +kernel | fail "the module does not admit a static binding for this source protocol"
def table : Table := result.get compatible
theorem allBindings (t : Table) : Realizes moduleBytes %[1]s t ↔ Extends table t :=
  bindings_iff (Option.some_get compatible).symm t
theorem binding : Realizes moduleBytes %[1]s table :=
  (allBindings table).mpr (Koto.UtilityBinding.Extends.refl _)
#print axioms binding
#print axioms allBindings
`, plan)
	fmt.Fprintf(b, "end %s\nopen %s\ndef main (args : List String) : IO UInt32 :=\n  Koto.UtilityBinding.replay moduleBytes table (fun path => %s.checkSource path ", namespace, namespace, reader)
	WriteSourceBytes(b, string(source))
	fmt.Fprintf(b, " %s) args\n", program)
	return b.String()
}
