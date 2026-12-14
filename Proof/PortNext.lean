import Proof.PortCut

/-! What an unfinished participant may commit at a reported cut. -/
namespace Koto.Port.Cut
open Lifetime.Causal

def missing (g : Graph) (x : Counts Nat) (i : Nat) : List (Occurrence Nat) :=
  (g.edges.filter fun d => decide (d.event.lane = i ∧ d.event.index = x i ∧
    x d.requires.lane ≤ d.requires.index)).map Dependency.requires

theorem missing_iff (g : Graph) (x : Counts Nat) (i : Nat) :
    missing g x i = [] ↔ Enabled g.edges x i := by
  simp [missing, List.filter_eq_nil_iff, Enabled]

/-- Only giving up the slot requires all its loans to have ended. -/
def borrowers (l : Lifetime.Loans) (c : Cursor) : List Lifetime.Key :=
  match c.rest with
  | .release r :: _ | .delegate r :: _ => c.ledger.live.filter fun q => decide (r ∈ l q)
  | _ => []

def noLoans : Lifetime.Loans := fun _ => []

/-- Project the effect on liveness of final completions, with no new admissions. -/
def afterCompletions (c : Cursor) (done : List Lifetime.Key) : Cursor :=
  {c with ledger := {c.ledger with live := c.ledger.live.filter fun q => decide (q ∉ done)}}

private theorem guarded {α : Type} (p : Prop) [Decidable p] (f : Unit → Option α) :
    ((guard p : Option Unit) >>= f).isSome ↔ p ∧ (f ()).isSome := by
  by_cases h : p <;> simp [guard, h, failure]

private theorem giveUp (l : Lifetime.Loans) (c : Cursor) (r : Sequence.Resource)
    (done : List Lifetime.Key) :
    (relinquish l (afterCompletions c done) r).isSome ↔
      (relinquish noLoans c r).isSome ∧
      (c.ledger.live.filter fun q => decide (r ∈ l q)) ⊆ done := by
  have clear : Lifetime.Clear l (afterCompletions c done).ledger r ↔
      (c.ledger.live.filter fun q => decide (r ∈ l q)) ⊆ done := by
    simp only [Lifetime.Clear, afterCompletions, List.subset_def, List.mem_filter, decide_eq_true_eq]
    grind
  have free : Lifetime.Clear noLoans c.ledger r := by simp [Lifetime.Clear, noLoans]
  simp only [relinquish, guarded, Lifetime.advance, free, ← clear]
  grind [afterCompletions]

private theorem poll_iff (l : Lifetime.Loans) (c : Cursor) (v : Option Nat) (done : List Lifetime.Key) :
    (poll l (afterCompletions c done) true v).isSome ↔
      (poll noLoans c true v).isSome ∧ borrowers l c ⊆ done := by
  cases he : c.rest with
  | nil => simp [poll, afterCompletions, he]
  | cons a rest =>
    cases a <;> cases v <;> simp [poll, afterCompletions, he, borrowers, calls, guard, failure]
    all_goals first | exact giveUp l {c with rest} _ done | split <;> rfl

structure Next where
  here : Occurrence Nat
  entry : Entry
  retriesLeft : Nat
  waitingFor : List (Occurrence Nat)
  blockedBy : List Lifetime.Key
  canCommit : Bool
  deriving DecidableEq, Repr

def forecast (g : Graph) (x : Counts Nat) (i : Nat) (s : Service) (e : Entry) (n : Nat) : Next :=
  let ps := missing g x i
  let qs := borrowers s.loans s.final
  ⟨⟨i,x i⟩,e,n,ps,qs,ps.isEmpty && qs.isEmpty⟩

/-- Hold the paired word and all other observations fixed. Removing any
    subset of live loans enables this call exactly when it covers every
    reported borrower and the producer has already committed. -/
theorem commit_iff (g : Graph) (x : Counts Nat) (i : Nat) (s : Service) (e : Entry) (n : Nat)
    (possible : (poll noLoans s.final true e.2).isSome) (done : List Lifetime.Key) :
    let a := forecast g x i s e n
    a.waitingFor = [] ∧ a.blockedBy ⊆ done ↔
      Enabled g.edges x i ∧
      (advance s.loans (afterCompletions s.final done) (.poll s.final.worker true e.2)).isSome := by
  simp only [forecast, missing_iff, advance, show (afterCompletions s.final done).worker = s.final.worker from rfl,
    ite_true, poll_iff, possible, true_and]

theorem ready_iff (g : Graph) (x : Counts Nat) (i : Nat) (s : Service) (e : Entry) (n : Nat)
    (possible : (poll noLoans s.final true e.2).isSome) :
    (forecast g x i s e n).canCommit ↔
      Enabled g.edges x i ∧ (advance s.loans s.final (.poll s.final.worker true e.2)).isSome := by
  have empty : afterCompletions s.final [] = s.final := by
    unfold afterCompletions
    rw [List.filter_eq_self.mpr (by simp)]
  simpa [empty,forecast] using commit_iff g x i s e n possible []

/-- A returned role contributes no host call. For each other role first
    check the prescribed call with only the loan conflicts erased. -/
def frontier (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat)) (rows : List Row) :
    Option (List Next) := do
  let g := graph bs
  let x := counts (positions rows)
  let offers ← rows.zipIdx.mapM fun (r,i) => do
    let s := r.service
    match s.residual with
    | [] =>
      let [.ret ..] := s.final.rest | none
      return none
    | n :: _ =>
      let e ← (expected bs vs ts i)[x i]?
      guard (poll noLoans s.final true e.2).isSome
      return some (forecast g x i s e n)
  return offers.filterMap id

end Koto.Port.Cut
