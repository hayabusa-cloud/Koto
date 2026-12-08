import Proof.Execution

/-! Conditional polling bounds for the finite sequencing fragment.
    Credits are proof data. No scheduler or physical clock is modeled. -/

namespace Koto.Sequence

/-- At most `limit` noncommitting polls per action, carrying unused credit
    through prefixes. Only commitment resets the credit. -/
def pollBudget (limit : Nat) : Nat → List Observation → Option Nat
  | credit, [] => some credit
  | credit, o :: rest =>
    if o.control = .ok then pollBudget limit limit rest
    else if credit = 0 then none
    else pollBudget limit (credit - 1) rest

theorem pollBudget_append (limit credit : Nat) (xs ys : List Observation) :
    pollBudget limit credit (xs ++ ys) =
      (pollBudget limit credit xs).bind (fun next => pollBudget limit next ys) := by
  induction xs generalizing credit with
  | nil => rfl
  | cons o xs ih =>
    simp only [List.cons_append, pollBudget]
    split
    · exact ih limit
    · split
      · rfl
      · exact ih (credit - 1)

theorem pollBudget_credit {limit credit remaining : Nat} {os : List Observation}
    (accepted : pollBudget limit credit os = some remaining) (bound : credit ≤ limit) :
    remaining ≤ limit := by
  induction os generalizing credit with
  | nil =>
    simp only [pollBudget, Option.some.injEq] at accepted
    exact accepted ▸ bound
  | cons o os ih =>
    simp only [pollBudget] at accepted
    split at accepted
    · exact ih accepted (Nat.le_refl limit)
    · split at accepted
      · contradiction
      · exact ih accepted (by omega)

/-- Remaining action attempts under the supplied credit; zero at return. -/
def pollPotential (limit : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, credit => n * (limit + 1) + credit + 1

theorem pollPotential_initial (limit actions : Nat) :
    pollPotential limit actions limit = actions * (limit + 1) := by
  cases actions <;> simp [pollPotential, Nat.add_mul, Nat.add_assoc]

theorem pollPotential_zero {limit actions credit : Nat} :
    pollPotential limit actions credit = 0 ↔ actions = 0 := by
  cases actions <;> simp [pollPotential]

/-- Each admitted poll decreases potential by at least one. -/
theorem Run.poll_potential {first last : Config} {os : List Observation}
    (run : Run first os last) {limit credit remaining : Nat}
    (accepted : pollBudget limit credit os = some remaining) (bound : credit ≤ limit) :
    os.length + pollPotential limit last.program.actions remaining ≤
      pollPotential limit first.program.actions credit := by
  induction run generalizing credit with
  | nil =>
    simp only [pollBudget, Option.some.injEq] at accepted
    subst remaining
    simp
  | @cons first o middle os last step run ih =>
    cases step with
    | @commit a s next p progress valid =>
      simp only [pollBudget, ↓reduceIte] at accepted
      have tail := ih accepted (Nat.le_refl limit)
      rw [pollPotential_initial] at tail
      change os.length + pollPotential limit last.program.actions remaining ≤
        p.actions * (limit + 1) at tail
      change os.length + 1 + pollPotential limit last.program.actions remaining ≤
        p.actions * (limit + 1) + credit + 1
      omega
    | @wait a p s progress ctrl pending =>
      simp only [pollBudget, pending, ↓reduceIte] at accepted
      split at accepted
      · contradiction
      · have tail := ih accepted (by omega)
        simp only [Program.actions, pollPotential] at tail ⊢
        simp only [List.length_cons]
        omega

theorem Run.poll_bound {first last : Config} {os : List Observation}
    (run : Run first os last) {limit remaining : Nat}
    (accepted : pollBudget limit limit os = some remaining) :
    os.length ≤ first.program.actions * (limit + 1) := by
  have potential := run.poll_potential accepted (Nat.le_refl limit)
  rw [pollPotential_initial] at potential
  omega

/-- A run reaching the worst-case attempt bound has no remaining action. -/
theorem Run.poll_completion {first last : Config} {os : List Observation}
    (run : Run first os last) {limit remaining : Nat}
    (accepted : pollBudget limit limit os = some remaining)
    (enough : first.program.actions * (limit + 1) ≤ os.length) :
    ∃ v, last.program = .pure v := by
  have potential := run.poll_potential accepted (Nat.le_refl limit)
  rw [pollPotential_initial] at potential
  have empty : last.program.actions = 0 :=
    (pollPotential_zero (limit := limit) (credit := remaining)).mp (by omega)
  cases p : last.program with
  | pure v => exact ⟨v, rfl⟩
  | seq a rest => simp [p, Program.actions] at empty

/-- Bounded-response runs cannot supply arbitrarily many action attempts.
    This does not establish that an environment satisfies the premise. -/
theorem no_unbounded_budgeted_run (first : Config) (limit : Nat) :
    ¬(∀ n, ∃ os last remaining, os.length = n ∧ Run first os last ∧
      pollBudget limit limit os = some remaining) := by
  intro runs
  obtain ⟨os, last, remaining, length, run, budget⟩ :=
    runs (first.program.actions * (limit + 1) + 1)
  have bound := run.poll_bound budget
  omega

theorem MachineRun.poll_bound {first last : Machine} {os : List Observation}
    (run : MachineRun first os last) {limit remaining : Nat}
    (accepted : pollBudget limit limit os = some remaining) :
    os.length ≤ first.view.program.actions * (limit + 1) :=
  run.source_run.poll_bound accepted

/-- Any per-observation charge, including retries, is bounded under its
    explicit per-poll upper bound. Physical interpretation needs a host model. -/
theorem Run.poll_charge_bound {first last : Config} {os : List Observation}
    (run : Run first os last) {limit remaining ceiling : Nat}
    (accepted : pollBudget limit limit os = some remaining)
    (charge : Observation → Nat) (bounded : ∀ o ∈ os, charge o ≤ ceiling) :
    (os.map charge).sum ≤ first.program.actions * (limit + 1) * ceiling := by
  have sum : (os.map charge).sum ≤ os.length * ceiling := by
    clear run accepted
    induction os with
    | nil => simp
    | cons o os ih =>
      have head := bounded o (by simp)
      have tail := ih (fun v member => bounded v (by simp [member]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
      omega
  exact Nat.le_trans sum (Nat.mul_le_mul_right ceiling (run.poll_bound accepted))

namespace ProgressExamples

theorem zero_budget_rejects_wait :
    pollBudget 0 0 [⟨17, .wouldBlock⟩] = none := by decide

theorem progress_does_not_reset_credit :
    pollBudget 1 1 [⟨5, .errMore⟩, ⟨8, .fail 2⟩] = none := by decide

theorem commitment_resets_credit :
    pollBudget 1 1 [⟨5, .errMore⟩, ⟨0, .ok⟩, ⟨8, .fail 2⟩] = some 0 := by decide

theorem prefix_cannot_refresh_credit :
    pollBudget 1 1 [⟨0, .wouldBlock⟩] = some 0 ∧
    pollBudget 1 0 [⟨0, .wouldBlock⟩] = none := by decide

end ProgressExamples
end Koto.Sequence

namespace Koto.Execution

theorem Run.poll_bound {loans : Lifetime.Loans} {first last : State}
    {events : List Event} (run : Run loans first events last) {limit remaining : Nat}
    (accepted : Sequence.pollBudget limit limit (events.flatMap Event.observations) =
      some remaining) :
    (events.flatMap Event.observations).length ≤ first.source.program.actions * (limit + 1) :=
  run.source_run.poll_bound accepted

end Koto.Execution
