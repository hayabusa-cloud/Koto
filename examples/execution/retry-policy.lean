import Proof.CutoverProgress

namespace Koto.RetryPolicyExample
open RetryPolicy

/-- States 0 and 1 belong to the first worker. States 2 and 3 belong to
    the second. Each can spend its one retry by moving to its odd state. -/
def localWait : Graph 4 := fun x =>
  if x = 0 then [(1,1)] else if x = 2 then [(1,3)] else []

def transfer : Graph 4 := fun x =>
  localWait x ++ [(0, (#v[2,3,0,1] : Vector (Fin 4) 4)[x])]

/-- Each enabled handoff sends a spent worker to its peer with fresh credit. -/
def refill (outward back : Bool) : Graph 4 := fun x =>
  localWait x ++ (if outward && x == 1 then [(0,2)] else []) ++
    (if back && x == 3 then [(0,0)] else [])

theorem retained : infer localWait = some #v[1,0,1,0] ∧ infer transfer = some #v[1,0,1,0] := by decide

theorem refilled :
    infer (refill true false) = some #v[2,1,1,0] ∧
    infer (refill false true) = some #v[1,0,2,1] ∧ infer (refill true true) = none := by decide

/-- An independent worker can retry forever. An installation at state 0 can
    reach only the one allowed wait and the spent state 1. -/
def disconnected : Graph 3 := fun s =>
  if s = 0 then [(1,1)] else if s = 1 then [(0,1)] else [(1,2)]

theorem entry_allowances :
    infer disconnected = none ∧ allowance? disconnected 0 = some 1 ∧
    allowance? disconnected 1 = some 0 ∧ allowance? disconnected 2 = none := by decide

private theorem cycles (n : Nat) : Path (edges (refill true true)) 0 (4*n) (2*n) 0 := by
  induction n with
  | zero => exact .stop
  | succ n ih =>
    rw [show 4*(n+1) = 4*n+1+1+1+1 by omega,
        show 2*(n+1) = 1+(0+(1+(0+2*n))) by omega]
    exact .next (y := 1) (by unfold edges; decide)
      (.next (y := 2) (by unfold edges; decide)
        (.next (y := 3) (by unfold edges; decide)
          (.next (y := 0) (by unfold edges; decide) ih)))

/-- Each lap admits two actual waiting polls and two grants. Any live
    borrowers and the pending source action survive the entire execution. -/
theorem repeated_waits (loans : Lifetime.Loans) (st : BranchExecution.State)
    (active : st.source.program.depth ≠ 0) (ticket n : Nat) :
    ∃ ps es, Cutover.Progress.Window loans (edges (refill true true))
      ⟨st,ticket⟩ 0 ps es ⟨st,ticket+4*n⟩ 0 ∧ (Cutover.Progress.observations es).length = 2*n := by
  have single := (Cutover.Progress.perPacket_iff (refill true true)).mp (by decide)
  exact Cutover.Progress.realize_path single active (cycles n) ticket

theorem refills_exhaust_every_budget (loans : Lifetime.Loans) (s : Cutover.State)
    (active : s.endpoint.source.program.depth ≠ 0)
    (before : Sequence.pollBudget limit limit (Cutover.Progress.observations past) = some credit) :
    ¬ Cutover.Progress.Fits loans s (edges (refill true true)) 0 past limit := by
  intro fits
  have single := (Cutover.Progress.perPacket_iff (refill true true)).mp (by decide)
  have bound := ((Cutover.Progress.paths_iff before single).mp fits).resolve_left active
  have impossible := bound (cycles (credit+1))
  omega

end Koto.RetryPolicyExample
