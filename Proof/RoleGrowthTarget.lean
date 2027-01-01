import Proof.Artifact
import Proof.RoleGrowthWasm

/-! A single import table serves both pieces of a round, even if
    different names in another deployment share the same implementation. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth
open Koto.UtilityTarget Koto.UtilityBinding

variable [BEq α]

def ports (g : Growth α) := g.period.eraseDups

/-- Number imports by first use in round one, the first round that uses
    both blocks. No role name is consulted during the counted loop. -/
def slots (g : Growth α) : Growth Nat := g.map (g.ports.idxOf ·)

variable [LawfulBEq α]

theorem in_bounds (g : Growth α) : ∀ i ∈ g.slots.period, i < g.ports.length := by
  have eq : g.slots.period = g.period.map (g.ports.idxOf ·) := by simp [slots,period,map]
  rw [eq]
  intro i occurs
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp occurs
  exact List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr mem)

theorem layout (g : Growth α) (i : Nat) :
    (g.slots.round i).map (fun j => g.ports[j]?) = (g.round i).map some := by
  rw [slots,map_round,List.map_map]
  apply List.map_congr_left
  intro r mem
  have used : r ∈ g.period := by
    rcases List.mem_append.mp mem with a | b
    · apply List.mem_append_left
      clear mem
      induction i with
      | zero => simp [copies] at a
      | succ i ih => exact (List.mem_append.mp a).elim ih id
    · exact List.mem_append_right _ b
  have ok := List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr used)
  simp [ports,List.getElem?_eq_getElem ok,List.getElem_idxOf ok]

def native (ext : String) (g : Growth α) : Except String ByteArray := do
  let n := g.ports.length
  let p := g.slots
  if ext == "wasm" then Wasm.encode n p
  else return (← UtilityTarget.text ext n p.finish (some p.increment)).toUTF8

def renderRound (original : ByteArray) (names : List String) (s : Source) (p : Growth (Fin names.length))
    (_ : Certified s p) (args : List String) : IO UInt32 := do
  let [input,output] := args | throw <| IO.userError "supply the source and output paths"
  checkSource input original names s
  let bytes ← IO.ofExcept (native ((System.FilePath.mk output).extension.getD "") (bind names p))
  Koto.Artifact.writeBytes output bytes
  return 0

theorem read_native {g : Growth α} (image : native "wasm" g = .ok bytes) :
    Wasm.decode bytes = some (g.ports.length,g.slots) :=
  Wasm.decode_encode g.in_bounds image

namespace Wasm

def AllRounds (t : Table) (p : Growth Nat) (g : Growth String) :=
  ∀ i, Matches t (p.round i) (g.round i)

private theorem split_rounds {p : Growth Nat} {g : Growth String}
    (z : Matches t (p.round 0) (g.round 0)) (o : Matches t (p.round 1) (g.round 1)) :
    Matches t p.increment g.increment ∧ Matches t p.finish g.finish := by
  simp only [Matches,round,copies,List.nil_append,List.map_append] at z o
  exact ⟨List.append_cancel_right (z ▸ o),z⟩

theorem blocks (t : Table) (p : Growth Nat) (g : Growth String) :
    AllRounds t p g ↔ Matches t p.increment g.increment ∧ Matches t p.finish g.finish := by
  constructor
  · exact fun h => split_rounds (h 0) (h 1)
  · rintro ⟨u,v⟩ i
    unfold Matches at *
    have rep : (copies p.increment i).map (fun j => t[j]?) =
        (copies g.increment i).map (fun r => some (some r)) := by
      induction i <;> simp_all [copies]
    simp only [round,List.map_append,rep,v]

/-- Round one alone forgets where the loop ends. Rounds zero and one
    together decide the static binding for every counter value. -/
theorem two_rounds (t : Table) (p : Growth Nat) (g : Growth String) :
    AllRounds t p g ↔ Matches t (p.round 0) (g.round 0) ∧ Matches t (p.round 1) (g.round 1) := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · rintro ⟨z,o⟩
    exact (blocks ..).mpr (split_rounds z o)

def infer (bytes : ByteArray) (g : Growth String) : Option Table := do
  let (n,p) ← decode bytes
  let first ← fill (Array.replicate n none) p.increment g.increment
  fill first p.finish g.finish

def Realizes (bytes : ByteArray) (g : Growth String) (installed : Table) : Prop :=
  match decode bytes with
  | some (n,p) => installed.size = n ∧ AllRounds installed p g
  | none => False

theorem principal (bytes : ByteArray) (g : Growth String) (t : Table) :
    (∃ result, infer bytes g = some result ∧ Extends result t) ↔ Realizes bytes g t := by
  cases decoded : decode bytes with
  | none => simp [infer,Realizes,decoded]
  | some pair =>
    obtain ⟨n,p⟩ := pair
    simp only [Realizes,decoded,blocks,infer,Bind.bind,Option.bind]
    have first := fill_spec (Array.replicate n none) t p.increment g.increment
    cases res : fill (Array.replicate n none) p.increment g.increment with
    | none =>
      simp [res,empty_extends] at first
      simp
      intro size
      exact fun fit => False.elim (first size fit)
    | some m =>
      simp [res,empty_extends] at first
      simpa [first,and_assoc] using fill_spec m t p.finish g.finish

theorem bindings_iff (ok : infer bytes g = some result) (t : Table) :
    Realizes bytes g t ↔ Extends result t := by
  simpa [ok] using (principal bytes g t).symm

end Wasm
end Koto.RecursiveFunctions.Usage.Roles.Growth
