import Proof.Composition

namespace Koto.Sequence

/-- Static instructions plus an unrestricted constant result. -/
structure Flat where
  code : List Action
  value : Value
  deriving DecidableEq, Repr

def lower : Program → Flat
  | .pure v => ⟨[], v⟩
  | .seq a p => let tail := lower p; ⟨a :: tail.code, tail.value⟩

def Flat.raise (f : Flat) : Program :=
  f.code.foldr Program.seq (.pure f.value)

theorem raise_lower (p : Program) : (lower p).raise = p := by
  induction p <;> simp_all [lower, Flat.raise]

theorem lower_raise (f : Flat) : lower f.raise = f := by
  rcases f with ⟨code, value⟩
  induction code with
  | nil => rfl
  | cons a code ih =>
    simp only [Flat.raise, List.foldr_cons, lower]
    exact congrArg (fun f : Flat => (⟨a :: f.code, f.value⟩ : Flat)) ih

def Program.actionCost (cost : Action → Nat) : Program → Nat
  | .pure _ => 0
  | .seq a p => cost a + p.actionCost cost

def Flat.actionCost (f : Flat) (cost : Action → Nat) : Nat :=
  (f.code.map cost).sum

theorem lowering_cost (p : Program) (cost : Action → Nat) :
    (lower p).actionCost cost = p.actionCost cost := by
  induction p <;> simp_all [lower, Flat.actionCost, Program.actionCost]

theorem lowering_size (p : Program) : (lower p).code.length = p.actions := by
  induction p <;> simp_all [lower, Program.actions]

structure Machine where
  plan : Flat
  position : Nat
  state : State
  deriving DecidableEq, Repr

def Machine.view (m : Machine) : Config :=
  ⟨(⟨m.plan.code.drop m.position, m.plan.value⟩ : Flat).raise, m.state⟩

def start (p : Program) (s : State) : Machine := ⟨lower p, 0, s⟩

theorem start_view (p : Program) (s : State) : (start p s).view = ⟨p, s⟩ := by
  change Config.mk (lower p).raise s = _
  rw [raise_lower]

inductive MachineStep : Machine → Observation → Machine → Prop where
  | commit (fetch : f.code[i]? = some a) (valid : a.Valid s next) :
      MachineStep ⟨f, i, s⟩ ⟨progress, .ok⟩ ⟨f, i + 1, next⟩
  | wait (fetch : f.code[i]? = some a) {ctrl : Control} (pending : ctrl ≠ .ok) :
      MachineStep ⟨f, i, s⟩ ⟨progress, ctrl⟩ ⟨f, i, s⟩

theorem instruction_tail {xs : List Action} {i : Nat} {a : Action}
    (fetch : xs[i]? = some a) : xs.drop i = a :: xs.drop (i + 1) := by
  obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp fetch
  simpa [same] using List.drop_eq_getElem_cons bound

theorem MachineStep.source_step {m next : Machine} {o : Observation}
    (step : MachineStep m o next) : Step m.view o next.view := by
  cases step with
  | commit fetch valid =>
    simp only [Machine.view, Flat.raise, instruction_tail fetch, List.foldr_cons]
    exact .commit valid
  | wait fetch pending =>
    simp only [Machine.view, Flat.raise, instruction_tail fetch, List.foldr_cons]
    exact .wait pending

theorem MachineStep.position_bound {m next : Machine} {o : Observation}
    (step : MachineStep m o next) : next.position ≤ next.plan.code.length := by
  cases step with
  | commit fetch =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp fetch
    exact bound
  | wait fetch =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp fetch
    exact Nat.le_of_lt bound

theorem MachineStep.noncommitting {m next : Machine} {o : Observation}
    (step : MachineStep m o next) (pending : o.control ≠ .ok) : next = m := by
  cases step with
  | commit => exact False.elim (pending rfl)
  | wait => rfl

theorem source_machine_step {m : Machine} {o : Observation} {next : Config}
    (step : Step m.view o next) :
    ∃ target, MachineStep m o target ∧ target.view = next := by
  rcases m with ⟨f, i, s⟩
  cases remaining : f.code.drop i with
  | nil =>
    simp only [Machine.view, Flat.raise, remaining, List.foldr_nil] at step
    cases step
  | cons a rest =>
    have fetch : f.code[i]? = some a := by
      have h := congrArg List.head? remaining
      simpa only [List.head?_drop, List.head?_cons] using h
    have tail : f.code.drop (i + 1) = rest := by
      have h := instruction_tail fetch
      rw [remaining] at h
      exact (List.cons.inj h).2.symm
    simp only [Machine.view, Flat.raise, remaining, List.foldr_cons] at step
    cases step with
    | commit valid =>
      refine ⟨⟨f, i + 1, _⟩, .commit fetch valid, ?_⟩
      simp [Machine.view, Flat.raise, tail]
    | wait pending =>
      refine ⟨⟨f, i, s⟩, .wait fetch pending, ?_⟩
      simp [Machine.view, Flat.raise, remaining]

inductive MachineRun : Machine → List Observation → Machine → Prop where
  | nil : MachineRun m [] m
  | cons : MachineStep m o next → MachineRun next os last → MachineRun m (o :: os) last

theorem MachineRun.source_run {m last : Machine} {os : List Observation}
    (run : MachineRun m os last) : Run m.view os last.view := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact .cons step.source_step ih

theorem source_machine_run {first last : Config} {os : List Observation}
    (run : Run first os last) {m : Machine} (same : m.view = first) :
    ∃ target, MachineRun m os target ∧ target.view = last := by
  induction run generalizing m with
  | nil => exact ⟨m, .nil, same⟩
  | cons step _ ih =>
    rw [← same] at step
    obtain ⟨middle, targetStep, view⟩ := source_machine_step step
    obtain ⟨target, targetRun, result⟩ := ih view
    exact ⟨target, .cons targetStep targetRun, result⟩

theorem checked_machine_preserves {p : Program} {s : State} {out : Result}
    {os : List Observation} {last : Machine}
    (accepted : check p s = some out) (run : MachineRun (start p s) os last) :
    last.state.WF ∧ Typed last.view.program last.state out := by
  apply checked_run_preserves (last := last.view) accepted
  simpa [start_view] using run.source_run

end Koto.Sequence
