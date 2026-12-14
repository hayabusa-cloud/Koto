import Proof.RoleGrowthTarget
open Koto.RecursiveFunctions.Usage
open Koto.RecursiveFunctions.Usage.Roles
namespace Koto.RoleCertificate
def names : List String := [String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[115,99,111,114,101]⟩]
def program : Source := (.app (.app (.recFun (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)) (.lam (.var 0) (.app (.app (.var 2) (.lam (.var 0) (.app (.var 5) (.app (.var 2) (.var 0))))) (.app (.var 5) (.app (.var 1) (.var 0)))))) (.lam (.var 0) (.var 0))) (.var 0))
theorem typed : (elaborate names.length program).isSome = true := by
  first | decide +kernel | fail "the role body does not check at its declared interface"
def parsed := Growth.read names.length program.raw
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
open Koto.UtilityTarget
theorem layout (i : Nat) :
    (calls.slots.round i).map (fun j => (bindings calls.period)[j]?) = (calls.round i).map some :=
  calls.layout i
theorem wasmLayout {bytes : ByteArray} (image : Growth.native "wasm" calls = .ok bytes) :
    Growth.Wasm.decode bytes = some ((bindings calls.period).length,calls.slots) :=
  Growth.read_native image
#print axioms layout
#print axioms wasmLayout
end Koto.RoleCertificate
open Koto.RoleCertificate
def main (args : List String) : IO UInt32 := Growth.renderRound ⟨#[91,34,107,111,116,111,47,114,111,108,101,115,47,49,34,44,91,34,99,97,109,101,114,97,34,44,34,115,99,111,114,101,34,93,44,91,34,97,112,112,34,44,91,34,97,112,112,34,44,91,34,114,101,99,34,44,91,34,97,114,114,34,44,48,44,48,93,44,91,34,97,114,114,34,44,48,44,48,93,44,91,34,108,97,109,34,44,48,44,91,34,97,112,112,34,44,91,34,97,112,112,34,44,50,44,91,34,108,97,109,34,44,48,44,91,34,97,112,112,34,44,53,44,91,34,97,112,112,34,44,50,44,48,93,93,93,93,44,91,34,97,112,112,34,44,53,44,91,34,97,112,112,34,44,49,44,48,93,93,93,93,93,44,91,34,108,97,109,34,44,48,44,48,93,93,44,48,93,93,10]⟩ names program schedule meaning args
