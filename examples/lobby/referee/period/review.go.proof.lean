import Proof.RoleCycleTarget
open Koto.RecursiveFunctions.Usage
open Koto.RecursiveFunctions.Usage.Roles
namespace Koto.RoleCertificate
def names : List String := [String.fromUTF8! ⟨#[102,105,114,115,116]⟩, String.fromUTF8! ⟨#[115,101,99,111,110,100]⟩, String.fromUTF8! ⟨#[116,104,105,114,100]⟩, String.fromUTF8! ⟨#[97,119,97,114,100]⟩]
def program : Source := (.app (.recFun (.var 0) (.var 0) (.app (.var 6) (.app (.var 1) (.app (.var 5) (.app (.var 4) (.app (.var 3) (.var 0))))))) (.var 0))
def fuel : Nat := 4
theorem typed : (elaborate names.length program).isSome = true := by
  first | decide +kernel | fail "the role body does not check at its declared interface"
def recurrence := Cycle.search names.length program.raw fuel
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
open Koto.UtilityTarget
def part : Cycle.Block := .period
def calls := (Cycle.bind names schedule).block part
theorem layout : (instructions calls).map (fun i => (bindings calls)[i]?) = calls.map some := decode calls
#print axioms layout
theorem wasmLayout {bytes : ByteArray} (image : Koto.UtilityTarget.render "wasm" calls = .ok bytes) :
    Koto.UtilityBytes.read bytes = some ((Koto.UtilityTarget.bindings calls).length, Koto.UtilityTarget.instructions calls) :=
  Koto.UtilityBytes.read_render image
#print axioms wasmLayout
end Koto.RoleCertificate
open Koto.RoleCertificate
def main (args : List String) : IO UInt32 := Cycle.renderBlock ⟨#[91,34,107,111,116,111,47,114,111,108,101,115,47,49,34,44,91,34,102,105,114,115,116,34,44,34,115,101,99,111,110,100,34,44,34,116,104,105,114,100,34,44,34,97,119,97,114,100,34,93,44,91,34,97,112,112,34,44,91,34,114,101,99,34,44,48,44,48,44,91,34,97,112,112,34,44,54,44,91,34,97,112,112,34,44,49,44,91,34,97,112,112,34,44,53,44,91,34,97,112,112,34,44,52,44,91,34,97,112,112,34,44,51,44,48,93,93,93,93,93,93,44,48,93,93,10]⟩ names program schedule meaning part args
