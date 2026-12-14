import Proof.RoleGrowthRouteImage
open Koto.RecursiveFunctions.Usage
open Koto.RecursiveFunctions.Usage.Roles
namespace Koto.RoleCertificate
def names : List String := [String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[115,99,111,114,101]⟩, String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[115,99,111,114,101]⟩, String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[115,99,111,114,101]⟩]
def entry : Nat := 0
def sites : Growth.Route.Rows := [(none, [1]), (some [String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩], [0, 2, 3]), (some [String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[115,99,111,114,101]⟩, String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[99,97,109,101,114,97]⟩, String.fromUTF8! ⟨#[115,99,111,114,101]⟩], [3]), (some [String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩, String.fromUTF8! ⟨#[105,110,115,112,101,99,116]⟩], [])]
def program : Source := (.app (.app (.recFun (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)) (.lam (.var 0) (.app (.app (.var 2) (.lam (.var 0) (.app (.var 10) (.app (.var 9) (.app (.var 8) (.app (.var 7) (.app (.var 6) (.app (.var 5) (.app (.var 2) (.var 0)))))))))) (.app (.var 1) (.var 0))))) (.lam (.var 0) (.var 0))) (.var 0))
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
theorem valid : Growth.Route.Valid names entry sites := by
  first | decide +kernel | fail "every site must bind the same number of role positions"
def policy := Growth.Route.graph valid
def labels := Growth.Route.lookup valid
def start : Fin sites.length := ⟨entry,valid.1⟩
def stored := Growth.Route.retain policy schedule labels
def length := Growth.Route.calls policy schedule labels start
theorem retention : Growth.Route.Contract names.length program.raw policy labels
    (Growth.Route.size schedule labels) stored :=
  Growth.Route.checked policy schedule labels meaning
theorem layout (finite : 0 < stored start) :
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
def main (args : List String) : IO UInt32 := Growth.Route.render ⟨#[91,34,107,111,116,111,47,114,111,108,101,115,47,49,34,44,91,34,99,97,109,101,114,97,34,44,34,115,99,111,114,101,34,44,34,99,97,109,101,114,97,34,44,34,115,99,111,114,101,34,44,34,99,97,109,101,114,97,34,44,34,115,99,111,114,101,34,93,44,91,34,97,112,112,34,44,91,34,97,112,112,34,44,91,34,114,101,99,34,44,91,34,97,114,114,34,44,48,44,48,93,44,91,34,97,114,114,34,44,48,44,48,93,44,91,34,108,97,109,34,44,48,44,91,34,97,112,112,34,44,91,34,97,112,112,34,44,50,44,91,34,108,97,109,34,44,48,44,91,34,97,112,112,34,44,49,48,44,91,34,97,112,112,34,44,57,44,91,34,97,112,112,34,44,56,44,91,34,97,112,112,34,44,55,44,91,34,97,112,112,34,44,54,44,91,34,97,112,112,34,44,53,44,91,34,97,112,112,34,44,50,44,48,93,93,93,93,93,93,93,93,93,44,91,34,97,112,112,34,44,49,44,48,93,93,93,93,44,91,34,108,97,109,34,44,48,44,48,93,93,44,48,93,93,10]⟩ ⟨#[91,34,107,111,116,111,47,114,111,117,116,101,115,47,49,34,44,32,48,44,32,91,10,32,32,91,110,117,108,108,44,32,91,49,93,93,44,10,32,32,91,91,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,93,44,32,91,48,44,32,50,44,32,51,93,93,44,10,32,32,91,91,34,99,97,109,101,114,97,34,44,32,34,99,97,109,101,114,97,34,44,32,34,115,99,111,114,101,34,44,32,34,99,97,109,101,114,97,34,44,32,34,99,97,109,101,114,97,34,44,32,34,115,99,111,114,101,34,93,44,32,91,51,93,93,44,10,32,32,91,91,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,44,32,34,105,110,115,112,101,99,116,34,93,44,32,91,93,93,10,93,93,10]⟩ names program schedule meaning entry sites valid args
