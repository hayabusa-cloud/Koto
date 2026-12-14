// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"encoding/json"
	"fmt"
	"strings"
)

// RouteCertificate supplies the same role body and move policy to the
// retention report and to the common block for every reachable installation.
func RouteCertificate(input, routes []byte) (string, error) {
	return routeCertificate(input, routes, nil)
}

// RouteBindingCertificate checks the supplied module at every reply phase
// and reachable site, allowing a different static import table per installation.
func RouteBindingCertificate(input, routes, wasm []byte) (string, error) {
	if len(wasm) == 0 {
		return "", fmt.Errorf("empty WebAssembly module")
	}
	return routeCertificate(input, routes, wasm)
}

func routeCertificate(input, routes, wasm []byte) (string, error) {
	if len(routes) == 0 {
		return "", fmt.Errorf("missing koto/routes/1 policy")
	}
	return utilityCertificate(input, 0, utilityRequest{mode: growthOutput, routes: routes, wasm: wasm})
}

func writeRoutes(b *strings.Builder, data []byte) error {
	doc, err := readUtility(data)
	if err != nil {
		return fmt.Errorf("routes: %w", err)
	}
	if len(doc) != 3 || doc[0] != "koto/routes/1" {
		return fmt.Errorf("expected [\"koto/routes/1\", entry, sites]")
	}
	rows, ok := doc[2].([]any)
	if !ok || len(rows) == 0 {
		return fmt.Errorf("routes require at least one site")
	}
	site := func(a any) (int, error) {
		if number, ok := a.(json.Number); ok {
			if v, err := number.Int64(); err == nil && v >= 0 && v < int64(len(rows)) {
				return int(v), nil
			}
		}
		return 0, fmt.Errorf("expected a site index between 0 and %d", len(rows)-1)
	}
	entry, err := site(doc[1])
	if err != nil {
		return fmt.Errorf("entry: %w", err)
	}
	fmt.Fprintf(b, "def entry : Nat := %d\ndef sites : Growth.Route.Rows := [", entry)
	for i, row := range rows {
		fields, ok := row.([]any)
		if !ok || len(fields) != 2 {
			return fmt.Errorf("site %d requires [bindings, destinations]", i)
		}
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteByte('(')
		if fields[0] == nil {
			b.WriteString("none")
		} else {
			b.WriteString("some ")
			if err := writeBindings(b, fields[0]); err != nil {
				return fmt.Errorf("site %d: %w", i, err)
			}
		}
		destinations, ok := fields[1].([]any)
		if !ok {
			return fmt.Errorf("site %d requires an array of destinations", i)
		}
		b.WriteString(", [")
		for j, edge := range destinations {
			to, err := site(edge)
			if err != nil {
				return fmt.Errorf("site %d: %w", i, err)
			}
			if j > 0 {
				b.WriteString(", ")
			}
			fmt.Fprint(b, to)
		}
		b.WriteString("])")
	}
	b.WriteString("]\n")
	return nil
}

// RouteTransferCertificate compares the current report at each old site
// with the requirements at the new entry. Both policies use the same body.
func RouteTransferCertificate(input, previous, routes []byte) (string, error) {
	if len(previous) == 0 || len(routes) == 0 {
		return "", fmt.Errorf("expected two koto/routes/1 policies")
	}
	return utilityCertificate(input, 0, utilityRequest{mode: growthOutput, previousRoutes: previous, routes: routes})
}

func finishTransfer(b *strings.Builder, input, previous, routes []byte) string {
	b.WriteString(`theorem transfer : Growth.Route.Transfer names.length program.raw
    Previous.policy Previous.labels policy labels start Previous.stored (stored start) :=
  Growth.Route.transfer schedule Previous.policy Previous.labels policy labels start meaning
#print axioms Previous.retention
#print axioms retention
#print axioms transfer
end Koto.RoleCertificate
open Koto.RoleCertificate
def main (args : List String) : IO UInt32 := Growth.Route.replayTransfer `)
	for _, data := range [][]byte{input, previous, routes} {
		WriteSourceBytes(b, string(data))
		b.WriteByte(' ')
	}
	b.WriteString("names program schedule meaning Previous.entry Previous.sites Previous.valid entry sites valid transfer args\n")
	return b.String()
}

const routeProof = `theorem valid : Growth.Route.Valid names entry sites := by
  first | decide +kernel | fail "every site must bind the same number of role positions"
def policy := Growth.Route.graph valid
def labels := Growth.Route.lookup valid
def start : Fin sites.length := ⟨entry,valid.1⟩
def stored := Growth.Route.retain policy schedule labels
def length := Growth.Route.calls policy schedule labels start
theorem retention : Growth.Route.Contract names.length program.raw policy labels
    (Growth.Route.size schedule labels) stored :=
  Growth.Route.checked policy schedule labels meaning
`

func finishRoutes(b *strings.Builder, input, routes, wasm []byte) string {
	if wasm != nil {
		b.WriteString("def moduleBytes : ByteArray := ")
		WriteSourceBytes(b, string(wasm))
		b.WriteString(`
def decoded := Koto.UtilityBytes.read moduleBytes
theorem recognized : decoded.isSome = true := by
  first | decide +kernel | fail "expected a straight-line WebAssembly callback module"
def code := decoded.get recognized
theorem image : Koto.UtilityBytes.read moduleBytes = some code := (Option.some_get recognized).symm
def imports := Koto.UtilityBinding.Layout.scan code.1 code.2
def active := Growth.Route.cover policy start
theorem compatible : Growth.Route.Accepts policy schedule labels start imports := by
  apply Growth.Route.accepts_of_cover _ _ _ _ _ active
  · decide +kernel
  · decide +kernel
  · first | decide +kernel | fail "the call sequence must be empty exactly for a silent role body"
  · first | decide +kernel | fail "the module cannot serve every reachable phase. Check for an exact reply count, an incompatible call count or a repeated import distance"
theorem everywhere : Growth.Route.Everywhere policy labels program.raw start code.1 code.2 :=
  (Growth.Route.accepts_iff policy schedule labels meaning start image).mp compatible
theorem allBindings {y : Fin sites.length} (path : policy.Reach start y)
    (age : Nat) (table : Koto.UtilityBinding.Table) :
    let plan := schedule.map (labels y)
    let phase := ((age % stored start) % stored y) % plan.modulus
    Growth.Resume.Realizes moduleBytes (plan,phase) table ↔
      Koto.UtilityBinding.Extends (Growth.Resume.install plan phase imports) table :=
  Growth.Route.bindings_iff policy schedule labels meaning start y path image compatible age table
#print axioms retention
#print axioms compatible
#print axioms everywhere
#print axioms allBindings
end Koto.RoleCertificate
open Koto.RoleCertificate
def main (args : List String) : IO UInt32 := Growth.Route.replay `)
	} else {
		b.WriteString(`theorem layout (finite : 0 < stored start) :
    Growth.Route.Everywhere policy labels program.raw start length (List.range length) :=
  Growth.Route.universal policy schedule labels meaning start finite
theorem minimum {n : Nat} {js : List Nat}
    (ok : Growth.Route.Everywhere policy labels program.raw start n js) :
    0 < stored start ∧ length ≤ js.length ∧ length ≤ n :=
  Growth.Route.necessary policy schedule labels meaning start ok
theorem bindings {y : Fin sites.length} {t : Nat} {bytes : ByteArray}
    (finite : 0 < stored start) (path : policy.Reach start y)
    (image : Growth.Resume.native "wasm" length = .ok bytes)
    (phase : t < (schedule.map (labels y)).modulus) :
    ∃ table, Growth.Resume.infer bytes (schedule.map (labels y),t) = some table :=
  Growth.Route.installs policy schedule labels meaning start finite path image phase
#print axioms retention
#print axioms layout
#print axioms minimum
#print axioms bindings
end Koto.RoleCertificate
open Koto.RoleCertificate
def main (args : List String) : IO UInt32 := Growth.Route.render `)
	}
	WriteSourceBytes(b, string(input))
	b.WriteByte(' ')
	WriteSourceBytes(b, string(routes))
	b.WriteString(" names program schedule meaning entry sites valid")
	if wasm != nil {
		b.WriteString(" moduleBytes code image compatible")
	}
	b.WriteString(" args\n")
	return b.String()
}
