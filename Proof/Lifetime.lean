import Proof.Core

/-! A finite request ledger for host resource-retirement obligations.
    Physical correlation and the inventory of loans are explicit premises;
    this module does not model the kernel or implement a urex adapter. -/

namespace Koto.Lifetime

open Sequence (Resource)

structure Key where
  token : Nat
  generation : Nat
  deriving DecidableEq, Repr

abbrev Loans := Key → List Resource

structure State where
  issued : List Key := []
  live : List Key := []
  results : List Key := []
  cancellations : List Key := []
  retired : List Resource := []
  deriving DecidableEq, Repr

inductive Event where
  | admit (key : Key)
  | result (key : Key)
  | cancel (key : Key)
  | cqe (key : Key) (more : Bool)
  | release (resource : Resource)
  deriving DecidableEq, Repr

def Safe (loans : Loans) (s : State) : Prop :=
  ∀ q ∈ s.live, ∀ r ∈ loans q, r ∉ s.retired

def Clear (loans : Loans) (s : State) (r : Resource) : Prop :=
  ∀ q ∈ s.live, r ∉ loans q

instance (loans : Loans) (s : State) (r : Resource) : Decidable (Clear loans s r) :=
  inferInstanceAs (Decidable (∀ q ∈ s.live, r ∉ loans q))

def State.complete (s : State) (q : Key) (more : Bool) : State :=
  { s with live := if more then s.live else s.live.filter (· != q) }

/-- An admission is already accepted external work. A failed submission is
    outside this transition and must establish that it created no loan. -/
inductive Step (loans : Loans) : State → Event → State → Prop where
  | admit (fresh : q ∉ s.issued) (available : ∀ r ∈ loans q, r ∉ s.retired) :
      Step loans s (.admit q) { s with issued := q :: s.issued, live := q :: s.live }
  | result (pending : q ∈ s.live) :
      Step loans s (.result q) { s with results := q :: s.results }
  | cancel (pending : q ∈ s.live) :
      Step loans s (.cancel q) { s with cancellations := q :: s.cancellations }
  | cqe (pending : q ∈ s.live) : Step loans s (.cqe q more) (s.complete q more)
  | release (clear : Clear loans s r) (fresh : r ∉ s.retired) :
      Step loans s (.release r) { s with retired := r :: s.retired }

def advance (loans : Loans) (s : State) : Event → Option State
  | .admit q =>
    if q ∉ s.issued ∧ (∀ r ∈ loans q, r ∉ s.retired) then
      some { s with issued := q :: s.issued, live := q :: s.live } else none
  | .result q => if q ∈ s.live then some { s with results := q :: s.results } else none
  | .cancel q => if q ∈ s.live then some { s with cancellations := q :: s.cancellations } else none
  | .cqe q more => if q ∈ s.live then some (s.complete q more) else none
  | .release r =>
    if Clear loans s r ∧ r ∉ s.retired then some { s with retired := r :: s.retired } else none

theorem advance_iff {loans : Loans} {s next : State} {event : Event} :
    advance loans s event = some next ↔ Step loans s event next := by
  constructor
  · intro accepted
    cases event with
    | admit q =>
      simp only [advance] at accepted
      split at accepted
      · rename_i h; cases accepted; exact .admit h.1 h.2
      · contradiction
    | result q =>
      simp only [advance] at accepted
      split at accepted
      · rename_i h; cases accepted; exact .result h
      · contradiction
    | cancel q =>
      simp only [advance] at accepted
      split at accepted
      · rename_i h; cases accepted; exact .cancel h
      · contradiction
    | cqe q more =>
      simp only [advance] at accepted
      split at accepted
      · rename_i h; cases accepted; exact .cqe h
      · contradiction
    | release r =>
      simp only [advance] at accepted
      split at accepted
      · rename_i h; cases accepted; exact .release h.1 h.2
      · contradiction
  · intro step
    cases step <;> simp_all [advance]

inductive Run (loans : Loans) : State → List Event → State → Prop where
  | nil : Run loans s [] s
  | cons : Step loans s event middle → Run loans middle rest last →
      Run loans s (event :: rest) last

def execute (loans : Loans) : State → List Event → Option State
  | s, [] => some s
  | s, event :: rest => (advance loans s event).bind (fun next => execute loans next rest)

theorem execute_iff {loans : Loans} {s last : State} {events : List Event} :
    execute loans s events = some last ↔ Run loans s events last := by
  induction events generalizing s with
  | nil => simp only [execute, Option.some.injEq]; constructor <;> intro h
           · subst last; exact .nil
           · cases h; rfl
  | cons event rest ih =>
    constructor
    · simp only [execute, Option.bind_eq_some_iff]
      rintro ⟨next, step, run⟩
      exact .cons (advance_iff.mp step) (ih.mp run)
    · intro run
      cases run with
      | cons step run => simp [execute, advance_iff.mpr step, ih.mpr run]

theorem initial_safe (loans : Loans) : Safe loans ({} : State) := by
  simp [Safe]

def WellFormed (s : State) : Prop :=
  s.issued.Nodup ∧ s.live.Nodup ∧ (∀ q ∈ s.live, q ∈ s.issued) ∧ s.retired.Nodup

theorem initial_wellFormed : WellFormed ({} : State) := by
  simp [WellFormed]

theorem Step.preserves_wellFormed {loans : Loans} {s next : State} {event : Event}
    (step : Step loans s event next) (wf : WellFormed s) : WellFormed next := by
  rcases wf with ⟨issued, live, bound, retired⟩
  cases step with
  | admit fresh available =>
    refine ⟨List.nodup_cons.mpr ⟨fresh, issued⟩,
      List.nodup_cons.mpr ⟨fun h => fresh (bound _ h), live⟩, ?_, retired⟩
    intro q member
    rcases List.mem_cons.mp member with rfl | member
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (bound _ member)
  | result => exact ⟨issued, live, bound, retired⟩
  | cancel => exact ⟨issued, live, bound, retired⟩
  | @cqe q s more pending =>
    cases more with
    | true => exact ⟨issued, live, bound, retired⟩
    | false =>
      refine ⟨issued, live.filter _, ?_, retired⟩
      intro k member
      exact bound k (List.mem_filter.mp member).1
  | release clear fresh =>
    exact ⟨issued, live, bound, List.nodup_cons.mpr ⟨fresh, retired⟩⟩

theorem Run.preserves_wellFormed {loans : Loans} {s last : State} {events : List Event}
    (run : Run loans s events last) (wf : WellFormed s) : WellFormed last := by
  induction run with
  | nil => exact wf
  | cons step _ ih => exact ih (step.preserves_wellFormed wf)

theorem Step.preserves_safe {loans : Loans} {s next : State} {event : Event}
    (step : Step loans s event next) (safe : Safe loans s) : Safe loans next := by
  cases step with
  | admit fresh available =>
    intro q live r loan
    simp only [List.mem_cons] at live
    rcases live with rfl | live
    · exact available r loan
    · exact safe q live r loan
  | result => exact safe
  | cancel => exact safe
  | @cqe q s more pending =>
    intro k live r loan
    cases more with
    | true => exact safe k live r loan
    | false => exact safe k (List.mem_filter.mp live).1 r loan
  | release clear fresh =>
    intro q live r loan retired
    rcases List.mem_cons.mp retired with rfl | retired
    · exact clear q live loan
    · exact safe q live r loan retired

theorem Run.preserves_safe {loans : Loans} {s last : State} {events : List Event}
    (run : Run loans s events last) (safe : Safe loans s) : Safe loans last := by
  induction run with
  | nil => exact safe
  | cons step _ ih => exact ih (step.preserves_safe safe)

theorem Step.keeps_live {loans : Loans} {s next : State} {event : Event} {q : Key}
    (step : Step loans s event next) (live : q ∈ s.live)
    (notTerminal : event ≠ .cqe q false) : q ∈ next.live := by
  cases step with
  | admit => exact List.mem_cons_of_mem _ live
  | result => exact live
  | cancel => exact live
  | @cqe k s more pending =>
    cases more with
    | true => exact live
    | false =>
      apply List.mem_filter.mpr
      refine ⟨live, ?_⟩
      have different : q ≠ k := by intro eq; subst k; exact notTerminal rfl
      simpa using different
  | release => exact live

theorem Run.keeps_live {loans : Loans} {s last : State} {events : List Event} {q : Key}
    (run : Run loans s events last) (live : q ∈ s.live)
    (notTerminal : Event.cqe q false ∉ events) : q ∈ last.live := by
  induction run with
  | nil => exact live
  | cons step run ih =>
    exact ih (step.keeps_live live (fun eq => notTerminal (by simp [eq])))
      (fun member => notTerminal (List.mem_cons_of_mem _ member))

/-- Every initially live loan to a subsequently retired resource must have
    its own terminal event in the intervening trace. -/
theorem retirement_requires_terminal {loans : Loans} {s last : State}
    {events : List Event} {q : Key} {r : Resource}
    (run : Run loans s events last) (safe : Safe loans s)
    (live : q ∈ s.live) (loan : r ∈ loans q) (retired : r ∈ last.retired) :
    Event.cqe q false ∈ events := by
  by_cases present : Event.cqe q false ∈ events
  · exact present
  · exact False.elim (run.preserves_safe safe q (run.keeps_live live present) r loan retired)

theorem live_loan_blocks_release {loans : Loans} {s next : State} {q : Key} {r : Resource}
    (live : q ∈ s.live) (loan : r ∈ loans q) : ¬ Step loans s (.release r) next := by
  intro step
  cases step with
  | release clear _ => exact clear q live loan

/-- A cancellation-control CQE can only retire its own identity. -/
theorem other_completion_keeps_target {loans : Loans} {s next : State}
    {control target : Key} {more : Bool} (different : control ≠ target)
    (step : Step loans s (.cqe control more) next) (live : target ∈ s.live) :
    target ∈ next.live :=
  step.keeps_live live (by intro eq; cases eq; exact different rfl)

theorem generation_separates (token old fresh : Nat) (different : old ≠ fresh) :
    (Key.mk token old) ≠ (Key.mk token fresh) := by
  intro eq
  exact different (congrArg Key.generation eq)

theorem unknown_completion_rejected (loans : Loans) (s : State) (q : Key) (more : Bool)
    (unknown : q ∉ s.live) : advance loans s (.cqe q more) = none := by
  simp [advance, unknown]

def State.merge (left right : State) : State :=
  ⟨left.issued ++ right.issued, left.live ++ right.live,
    left.results ++ right.results, left.cancellations ++ right.cancellations,
    left.retired ++ right.retired⟩

/-- Separate safety is insufficient without the two cross-ledger conditions.
    This is a safety composition law, not an execution interleaving theorem. -/
theorem safe_merge_iff (loans : Loans) (left right : State) :
    Safe loans (left.merge right) ↔
      Safe loans left ∧ Safe loans right ∧
      (∀ q ∈ left.live, ∀ r ∈ loans q, r ∉ right.retired) ∧
      (∀ q ∈ right.live, ∀ r ∈ loans q, r ∉ left.retired) := by
  simp only [Safe, State.merge, List.mem_append, not_or, or_imp, forall_and]
  constructor
  · rintro ⟨⟨ll, rl⟩, ⟨lr, rr⟩⟩; exact ⟨ll, rr, lr, rl⟩
  · rintro ⟨ll, rr, lr, rl⟩; exact ⟨⟨ll, rl⟩, ⟨lr, rr⟩⟩

namespace Examples

def target : Key := ⟨7, 1⟩
def control : Key := ⟨8, 1⟩
def buffer : Resource := ⟨.buffer, 0⟩
def loans (q : Key) : List Resource := if q.token = target.token then [buffer] else []
def observed : List Event :=
  [.admit target, .result target, .cancel target, .admit control, .cqe control false]

theorem cancellation_and_result_do_not_retire :
    execute loans {} (observed ++ [.release buffer]) = none := by decide

theorem more_does_not_retire :
    execute loans {} (observed ++ [.cqe target true, .release buffer]) = none := by decide

theorem terminal_allows_retirement :
    (execute loans {} (observed ++ [.cqe target false, .release buffer])).isSome = true := by decide

theorem double_retirement_rejected :
    execute loans {} (observed ++ [.cqe target false, .release buffer, .release buffer]) = none := by decide

theorem retired_storage_cannot_be_readmitted :
    execute loans {} (observed ++ [.cqe target false, .release buffer, .admit ⟨7, 2⟩]) = none := by decide

end Examples
end Koto.Lifetime
