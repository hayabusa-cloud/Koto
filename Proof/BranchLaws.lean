import Proof.Branch
import Proof.Composition
import Proof.Progress

/-! Composition and conditional polling bounds for finite receive trees. -/

namespace Koto.Branch

open Sequence (State Result Resource pollBudget pollPotential)

def Program.then : Program → Program → Program
  | .pure _, q => q
  | .seq a p, q => .seq a (p.then q)
  | .receive yes no, q => .receive (yes.then q) (no.then q)

theorem Program.then_assoc (p q r : Program) :
    (p.then q).then r = p.then (q.then r) := by
  induction p <;> simp_all [Program.then]

theorem Typed.then {p q : Program} {s : State} {mid out : Result}
    (first : Typed p s mid) (second : Typed q mid.state out) :
    Typed (p.then q) s out := by
  induction first with
  | pure => exact second
  | seq action _ ih => exact .seq action (ih second)
  | receive action _ _ iy ino => exact .receive action (iy second) (ino second)

theorem checked_then {p q : Program} {s : State} {mid out : Result}
    (first : check p s = some mid) (second : check q mid.state = some out) :
    check (p.then q) s = some out :=
  check_iff.mpr ⟨(check_iff.mp first).1, (check_iff.mp first).2.then (check_iff.mp second).2⟩

theorem Typed.frame {p : Program} {s : State} {out : Result}
    (typed : Typed p s out) (extra : List Resource) :
    Typed p (s.frame extra) (out.frame extra) := by
  induction typed with
  | pure => exact .pure
  | seq action _ ih => exact .seq (action.frame extra) ih
  | receive action _ _ iy ino => exact .receive (action.frame extra) iy ino

theorem checked_frame {p : Program} {s : State} {out : Result}
    (accepted : check p s = some out) (extra : List Resource)
    (wf : (s.frame extra).WF) : check p (s.frame extra) = some (out.frame extra) :=
  check_iff.mpr ⟨wf, (check_iff.mp accepted).2.frame extra⟩

theorem Run.append {first middle last : Config} {xs ys : List Reply}
    (left : Run first xs middle) (right : Run middle ys last) :
    Run first (xs ++ ys) last := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

theorem Run.preserves {first last : Config} {replies : List Reply} {out : Result}
    (run : Run first replies last) (wf : first.state.WF)
    (typed : Typed first.program first.state out) :
    last.state.WF ∧ Typed last.program last.state out := by
  induction run with
  | nil => exact ⟨wf, typed⟩
  | cons step _ ih =>
    obtain ⟨wf', typed'⟩ := step.preserves wf typed
    exact ih wf' typed'

theorem Step.machine_step {first next : Config} {reply : Reply}
    (step : Step first reply next) {code : Code} {pc : Nat}
    (rep : Represents code pc first.program) :
    ∃ nextPC, MachineStep code ⟨pc, first.state⟩ reply ⟨nextPC, next.state⟩ ∧
      Represents code nextPC next.program := by
  cases step with
  | commit valid =>
    cases rep with
    | seq fetch tail => exact ⟨_, .commit fetch valid, tail⟩
  | @receive s next yes no progress value valid =>
    cases rep with
    | receive fetch left right =>
      exact ⟨_, .receive fetch valid, by cases value <;> assumption⟩
  | wait active pending =>
    refine ⟨pc, ?_, rep⟩
    cases rep with
    | pure => exact False.elim (active _ rfl)
    | seq fetch tail => exact .wait fetch (by intro v h; cases h) pending
    | receive fetch left right => exact .wait fetch (by intro v h; cases h) pending

theorem Run.machine_run {first last : Config} {replies : List Reply}
    (run : Run first replies last) {code : Code} {pc : Nat}
    (rep : Represents code pc first.program) :
    ∃ lastPC, MachineRun code ⟨pc, first.state⟩ replies ⟨lastPC, last.state⟩ ∧
      Represents code lastPC last.program := by
  induction run generalizing pc with
  | nil => exact ⟨pc, .nil, rep⟩
  | cons step _ ih =>
    obtain ⟨nextPC, head, related⟩ := step.machine_step rep
    obtain ⟨lastPC, tail, related'⟩ := ih related
    exact ⟨lastPC, .cons head tail, related'⟩

/-- Maximum number of actions on any remaining receive path. -/
def Program.depth : Program → Nat
  | .pure _ => 0
  | .seq _ p => p.depth + 1
  | .receive yes no => max yes.depth no.depth + 1

theorem Program.depth_zero {p : Program} : p.depth = 0 ↔ ∃ v, p = .pure v := by
  cases p <;> simp [Program.depth]

theorem Run.poll_potential {first last : Config} {replies : List Reply}
    (run : Run first replies last) {limit credit remaining : Nat}
    (accepted : pollBudget limit credit (replies.map Reply.observation) = some remaining)
    (bound : credit ≤ limit) :
    replies.length + pollPotential limit last.program.depth remaining ≤
      pollPotential limit first.program.depth credit := by
  induction run generalizing credit with
  | nil =>
    simp only [List.map_nil, pollBudget, Option.some.injEq] at accepted
    subst remaining
    simp
  | @cons first reply middle replies last step run ih =>
    cases step with
    | @commit a p s progress value next valid =>
      simp only [List.map_cons, pollBudget, ↓reduceIte] at accepted
      have tail := ih accepted (Nat.le_refl limit)
      rw [Sequence.pollPotential_initial] at tail
      change replies.length + pollPotential limit last.program.depth remaining ≤
        p.depth * (limit + 1) at tail
      change replies.length + 1 + pollPotential limit last.program.depth remaining ≤
        p.depth * (limit + 1) + credit + 1
      omega
    | @receive s next yes no progress value valid =>
      simp only [List.map_cons, pollBudget, ↓reduceIte] at accepted
      have tail := ih accepted (Nat.le_refl limit)
      rw [Sequence.pollPotential_initial] at tail
      have selected : (if value then yes else no).depth ≤ max yes.depth no.depth := by
        cases value <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have weight := Nat.mul_le_mul_right (limit + 1) selected
      change replies.length + pollPotential limit last.program.depth remaining ≤
        (if value then yes else no).depth * (limit + 1) at tail
      change replies.length + 1 + pollPotential limit last.program.depth remaining ≤
        max yes.depth no.depth * (limit + 1) + credit + 1
      omega
    | @wait p ctrl s progress value active pending =>
      simp only [List.map_cons, pollBudget, pending, ↓reduceIte] at accepted
      split at accepted
      · contradiction
      · have tail := ih accepted (by omega)
        have nonzero : p.depth ≠ 0 := fun zero =>
          (Program.depth_zero.mp zero).elim fun v same => active v same
        cases depth : p.depth with
        | zero => contradiction
        | succ n =>
          simp only [depth, pollPotential] at tail ⊢
          simp only [List.length_cons]
          omega

theorem Run.poll_bound {first last : Config} {replies : List Reply}
    (run : Run first replies last) {limit remaining : Nat}
    (accepted : pollBudget limit limit (replies.map Reply.observation) = some remaining) :
    replies.length ≤ first.program.depth * (limit + 1) := by
  have potential := run.poll_potential accepted (Nat.le_refl limit)
  rw [Sequence.pollPotential_initial] at potential
  omega

theorem Run.poll_completion {first last : Config} {replies : List Reply}
    (run : Run first replies last) {limit remaining : Nat}
    (accepted : pollBudget limit limit (replies.map Reply.observation) = some remaining)
    (enough : first.program.depth * (limit + 1) ≤ replies.length) :
    ∃ v, last.program = .pure v := by
  have potential := run.poll_potential accepted (Nat.le_refl limit)
  rw [Sequence.pollPotential_initial] at potential
  exact Program.depth_zero.mp
    ((Sequence.pollPotential_zero (limit := limit) (credit := remaining)).mp (by omega))

theorem no_unbounded_budgeted_run (first : Config) (limit : Nat) :
    ¬(∀ n, ∃ replies last remaining, replies.length = n ∧ Run first replies last ∧
      pollBudget limit limit (replies.map Reply.observation) = some remaining) := by
  intro runs
  obtain ⟨replies, last, remaining, length, run, budget⟩ :=
    runs (first.program.depth * (limit + 1) + 1)
  have bound := run.poll_bound budget
  omega

theorem MachineRun.poll_bound {code : Code} {first last : Machine} {replies : List Reply}
    {p : Program} (run : MachineRun code first replies last)
    (rep : Represents code first.position p) {limit remaining : Nat}
    (accepted : pollBudget limit limit (replies.map Reply.observation) = some remaining) :
    replies.length ≤ p.depth * (limit + 1) := by
  obtain ⟨rest, source, _⟩ := run.source_run rep
  exact source.poll_bound accepted

end Koto.Branch
