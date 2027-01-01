import Proof.Artifact
import Proof.RetryWitness
import Proof.ReplayJSON

namespace Koto.Cutover.Progress

/-- A finite packet window that spends exactly this many accepted waits. -/
def CanSpend (loans : Lifetime.Loans) (s : State) (g : RetryPolicy.Graph n) (x : Fin n)
    (k : Nat) : Prop :=
  ∃ ps es last y, Window loans (RetryPolicy.edges g) s x ps es last y ∧ (observations es).length = k

private theorem within (single : perPacket g = true) (credit : Nat) :
    (additional? s g x).any (· ≤ credit) = true ↔ ∀ k, CanSpend loans s g x k → k ≤ credit := by
  have start : Sequence.pollBudget credit credit (observations []) = some credit := rfl
  rw [additional_fits (loans := loans) start single]
  constructor
  · rintro fits k ⟨_,_,_,_,window,rfl⟩
    obtain ⟨left,valid⟩ := Option.isSome_iff_exists.mp (fits window)
    have count := (remaining start window.project.2.1 left).mp valid
    omega
  · intro bound ps es last y w
    have cost := bound _ ⟨ps,es,last,y,w,rfl⟩
    exact Option.isSome_iff_exists.mpr
      ⟨credit - (observations es).length,(remaining start w.project.2.1 _).mpr (by omega)⟩

theorem additional_exact (loans : Lifetime.Loans) (s : State) (x : Fin n)
    {g : RetryPolicy.Graph n} (single : perPacket g = true) :
    match additional? s g x with
    | some b => CanSpend loans s g x b ∧ ∀ k, CanSpend loans s g x k → k ≤ b
    | none => ∀ b, ∃ k, CanSpend loans s g x k ∧ b < k := by
  classical
  have limit := within (loans := loans) (s := s) (x := x) single
  cases computed : additional? s g x with
  | none =>
    intro b
    have noBound := limit b
    rw [computed] at noBound
    have exceeds : ¬∀ k, CanSpend loans s g x k → k ≤ b := fun bound => Bool.noConfusion (noBound.mpr bound)
    simpa [Classical.not_forall] using exceeds
  | some b =>
    have upper := limit b
    rw [computed] at upper
    have bound := upper.mp (by simp)
    refine ⟨?_,bound⟩
    cases b with
    | zero => exact ⟨[],[],s,x,.stop,rfl⟩
    | succ j =>
      apply Classical.byContradiction
      intro missing
      have lower := (limit j).mpr (by
        intro k w
        have le := bound k w
        have ne : k ≠ j+1 := fun e => missing (e ▸ w)
        omega)
      simp [computed] at lower
      omega

end Koto.Cutover.Progress

namespace Koto.RetryRequest

open Lean

/-- A packet either spends a wait or leaves the allowance intact. -/
def graph (rows : Vector (List (Bool × Fin n)) n) : RetryPolicy.Graph n :=
  fun x => rows[x].map fun (wait,dst) => (wait.toNat,dst)

theorem perPacket (rows : Vector (List (Bool × Fin n)) n) :
    Cutover.Progress.perPacket (graph rows) = true := by
  apply (Cutover.Progress.perPacket_iff _).mpr
  intro x c y move
  obtain ⟨⟨wait,dst⟩,_,eq⟩ := List.mem_map.mp move
  cases wait <;> cases eq <;> decide

private def edgeRows (steps : RetryWitness.Steps n) : List (List Nat) :=
  steps.map fun (cost,dst) => [cost,dst.val]

/-- Read the candidate independently from the mathematical graph in its certificate. -/
def encoding (g : RetryPolicy.Graph n) (entry : Fin n) : Json :=
  Json.mkObj [("entry",toJson entry.val),("states",toJson ((List.finRange n).map fun x => edgeRows (g x)))]

private def replayReport (g : RetryPolicy.Graph n) (entry : Fin n) (maximum : Option Nat) (credit : Nat)
    (extra : List (String × Json)) (args : List String) (wrap : Json → Json := id) : IO UInt32 := do
  let (path,output) ← match args with
    | [path] => pure (path,none)
    | [path,out] => pure (path,some out)
    | _ => throw <| IO.userError "supply a retry policy and optionally an output file"
  let input ← IO.ofExcept (ReplayJSON.parse (← IO.FS.readFile path))
  unless input == encoding g entry do
    throw <| IO.userError "retry policy differs from the proved entry or transitions"
  let result := wrap <| Json.mkObj ([("entry",toJson entry.val),("max_additional_waits",toJson maximum),
    ("fits",toJson (maximum.any (· ≤ credit)))] ++ extra)
  match output with
  | none => IO.println result.compress
  | some out => Koto.Artifact.writeText out result.compress
  return 0

def replay (g : RetryPolicy.Graph n) (entry : Fin n) (maximum : Option Nat) (credit : Nat)
    (args : List String) : IO UInt32 := replayReport g entry maximum credit [] args

/-- The entry solver decides whether an explanation is required. Each
    reported walk is checked independently of the search that proposed it. -/
def replayExplained (g : RetryPolicy.Graph n) (entry : Fin n) (maximum : Option Nat) (credit : Nat)
    (witness : Option (RetryWitness.Evidence n)) (args : List String)
    (wrap : Json → Json := id) : IO UInt32 := do
  if maximum.any (· ≤ credit) then
    unless witness.isNone do throw <| IO.userError "a fitting policy has a counterexample"
    return ← replayReport g entry maximum credit [] args wrap
  let some w := witness | throw <| IO.userError "missing retry counterexample"
  unless w.valid g entry && credit < w.spent (w.times credit) do
    throw <| IO.userError "invalid retry counterexample"
  let detail ← match w, maximum with
    | .path p, some b =>
      unless RetryWitness.cost p == b do throw <| IO.userError "retry path does not attain the maximum"
      pure <| Json.mkObj [("path",toJson (edgeRows p))]
    | .cycle p q, none =>
      pure <| Json.mkObj [("prefix",toJson (edgeRows p)),("cycle",toJson (edgeRows q)),
        ("repetitions",toJson (toString (w.times credit)))]
    | _, _ => throw <| IO.userError "retry counterexample disagrees with the entry allowance"
  replayReport g entry maximum credit [("counterexample",detail)] args wrap

end Koto.RetryRequest
