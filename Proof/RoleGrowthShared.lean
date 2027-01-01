import Proof.Artifact
import Proof.RoleGrowthTarget

/-! Compile both bindings of a round once. The two columns of the
    import list serve as the static callback tables. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth
open Koto.UtilityBinding

def column (g : Growth (String × String)) (pick : String × String → String) : Table :=
  (g.ports.map (fun pair => some (pick pair))).toArray

theorem dispatch (g : Growth (String × String)) (pick : String × String → String) :
    Wasm.AllRounds (g.column pick) g.slots (g.map pick) := by
  intro i
  have eq := congrArg (List.map (Option.map (fun pair => some (pick pair)))) (g.layout i)
  simpa [Matches,column,map_round,List.map_map,Function.comp_def] using eq

private theorem distinct (xs : List (String × String)) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact .nil
  | cons x rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun y => !(y == x)) rest
  simp only [List.length_cons]
  omega

private theorem both {a b : Table} {w : List (String × String)} {js : List Nat}
    (left : Matches a js (w.map Prod.fst)) (right : Matches b js (w.map Prod.snd))
    (p : String × String) (mem : p ∈ w) :
    ∃ j : Nat, a[j]? = some (some p.1) ∧ b[j]? = some (some p.2) := by
  induction w generalizing js with
  | nil => simp at mem
  | cons head tail ih =>
    cases js with
    | nil => simp [Matches] at left
    | cons j js =>
      simp only [Matches,List.map_cons,List.cons.injEq] at left right
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨j,left.1,right.1⟩
      · exact ih left.2 right.2 rest

/-- Each entry can supply only one pair. Even an unrelated loop realizing
    both traces with its own tables needs all pairs seen in round one. -/
theorem port_bound (g : Growth (String × String)) {slots : Growth Nat} {a b : Table}
    (left : Wasm.AllRounds a slots (g.map Prod.fst))
    (right : Wasm.AllRounds b slots (g.map Prod.snd)) :
    g.ports.length ≤ a.size := by
  let installed := (List.range a.size).map fun i => ((a[i]?.join.getD ""),(b[i]?.join.getD ""))
  have sub : g.ports ⊆ installed := by
    intro p mem
    have h := left 1
    have k := right 1
    rw [map_round] at h k
    have eq : g.round 1 = g.period := by simp [round,copies,period]
    rw [eq] at h k
    obtain ⟨j,hj,kj⟩ := both h k p (List.mem_eraseDups.mp mem)
    have inside := Array.getElem?_eq_some_iff.mp hj
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr inside.choose,by simp [hj,kj]⟩
  simpa [installed,ports] using (distinct g.period).length_le_of_subset sub

def paired (plan : Growth (Fin n)) (old next : Fin n → String) :=
  plan.map fun i => (old i,next i)

/-- A single round supports both installations with minimum static arity.
    Its own phase is the least report that supports either continuation. -/
structure Shared (g : Growth (String × String)) (a b : Growth String) : Prop where
  left : Wasm.AllRounds (g.column Prod.fst) g.slots a
  right : Wasm.AllRounds (g.column Prod.snd) g.slots b
  least {s : Growth Nat} {u v : Table} :
    Wasm.AllRounds u s a → Wasm.AllRounds v s b → g.ports.length ≤ u.size
  history : g.modulus = Nat.lcm a.modulus b.modulus
  module {bytes : ByteArray} : native "wasm" g = .ok bytes →
    Wasm.Realizes bytes a (g.column Prod.fst) ∧ Wasm.Realizes bytes b (g.column Prod.snd)

theorem shared (plan : Growth (Fin n)) (old next : Fin n → String) :
    Shared (plan.paired old next) (plan.map old) (plan.map next) := by
  let g := plan.paired old next
  have l : g.map Prod.fst = plan.map old := by simp [g,paired,map,List.map_map,Function.comp_def]
  have r : g.map Prod.snd = plan.map next := by simp [g,paired,map,List.map_map,Function.comp_def]
  rw [← l,← r]
  refine ⟨g.dispatch _,g.dispatch _,g.port_bound,g.paired_modulus,?_⟩
  intro bytes ok
  simp only [Wasm.Realizes,read_native ok]
  exact ⟨⟨by simp [column],g.dispatch _⟩,⟨by simp [column],g.dispatch _⟩⟩

open Lean

def renderChange (first second : ByteArray) (old names : List String) (arity : old.length = names.length)
    (s : Source) (plan : Growth (Fin names.length)) (_ : Certified s plan)
    (args : List String) : IO UInt32 := do
  let [before,input,output] := args | throw <| IO.userError "supply both sources and the output path"
  checkSource before first old s
  checkSource input second names s
  let previous := naming old arity
  let both := plan.paired previous fun i => names[i.val]
  let ext := (System.FilePath.mk output).extension.getD ""
  if ext == "json" then
    let a := (plan.map previous).modulus
    let current := bind names plan
    let handoff := Json.mkObj [("previous",toJson (alphabet a)),
      ("additional",toJson (alphabet (Phase.extra a current.modulus))),
      ("joint",toJson both.reports),("slots",toJson both.ports)]
    let result := Json.mkObj (("handoff",handoff) :: fields current)
    Koto.Artifact.writeText output (result.compress ++ "\n")
  else
    Koto.Artifact.writeBytes output (← IO.ofExcept (native ext both))
  return 0

end Koto.RecursiveFunctions.Usage.Roles.Growth
