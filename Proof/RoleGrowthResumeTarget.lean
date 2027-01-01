import Proof.Artifact
import Proof.RoleGrowthResume

/-! Compile the shortest repeating block and check a concrete installation
    against the call instructions decoded from a WebAssembly module. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
open Koto.UtilityBinding (Table Extends fill fill_spec empty_extends)
open Koto.UtilityTarget

def native (ext : String) (m : Nat) : Except String ByteArray := do
  if ext == "wasm" then wasm m (List.range m)
  else return (← text ext m (List.range m)).toUTF8

theorem read_native {m : Nat} (image : native "wasm" m = .ok bytes) :
    UtilityBytes.read bytes = some (m,List.range m) :=
  UtilityBytes.read_wasm (fun _ h => List.mem_range.mp h) image

def infer (bytes : ByteArray) (request : Growth String × Nat) : Option Table := do
  let (p,t) := request
  let (n,slots) ← UtilityBytes.read bytes
  if t < p.modulus ∧ LengthOK p slots.length then
    fill (Array.replicate n none) slots (labels p t slots.length)
  else none

def Realizes (bytes : ByteArray) (request : Growth String × Nat) (table : Table) : Prop :=
  let (p,t) := request
  match UtilityBytes.read bytes with
  | some (n,slots) => t < p.modulus ∧ table.size = n ∧ Serves p t slots table
  | none => False

theorem principal (bytes : ByteArray) (request : Growth String × Nat) (table : Table) :
    (∃ result, infer bytes request = some result ∧ Extends result table) ↔
      Realizes bytes request table := by
  obtain ⟨p,t⟩ := request
  cases decoded : UtilityBytes.read bytes with
  | none => simp [infer,Realizes,decoded]
  | some layout =>
    obtain ⟨n,slots⟩ := layout
    by_cases phase : t < p.modulus
    · have comm : p.commutes := by
        unfold modulus at phase
        split at phase
        · assumption
        · omega
      by_cases ok : LengthOK p slots.length
      · simpa [infer,Realizes,decoded,phase,ok,serves_iff p comm,empty_extends] using
          fill_spec (Array.replicate n none) table slots (labels p t slots.length)
      · simp [infer,Realizes,decoded,phase,ok,serves_iff p comm]
    · simp [infer,Realizes,decoded,phase]

theorem bindings_iff {request : Growth String × Nat} (ok : infer bytes request = some result) (table : Table) :
    Realizes bytes request table ↔ Extends result table := by
  simpa [ok] using (principal bytes request table).symm

theorem installs (all : Supports p m (List.range m)) (image : native "wasm" m = .ok bytes)
    (phase : t < p.modulus) : ∃ table, infer bytes (p,t) = some table := by
  obtain ⟨table,size,s⟩ := all t
  have ok : Realizes bytes (p,t) table := by simp [Realizes,read_native image,phase,size,s]
  obtain ⟨result,eq,_⟩ := (principal ..).mpr ok
  exact ⟨result,eq⟩

def render (original : ByteArray) (names : List String) (s : Source) (p : Growth (Fin names.length))
    (_ : Certified s p) (prior : Option (ByteArray × {old : List String // old.length = names.length}))
    (args : List String) : IO UInt32 := do
  let current := bind names p
  let (old,paths) ← match prior,args with
    | none,_ => pure (current,args)
    | some (first,⟨previous,arity⟩),before::rest => do
      checkSource before first previous s
      pure (p.map (naming previous arity),rest)
    | _,_ => throw <| IO.userError "supply the previous source path"
  let [input,output] := paths | throw <| IO.userError "supply the source and output paths"
  checkSource input original names s
  unless old.commutes && current.commutes do
    throw <| IO.userError "a noncommuting plan has no repeating resume block"
  let ext := (System.FilePath.mk output).extension.getD ""
  Koto.Artifact.writeBytes output (← IO.ofExcept (native ext (span old current)))
  return 0

end Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
