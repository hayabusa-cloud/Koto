import Proof.BranchLaws

/-! Finite receive trees coupled to physical-custody reports. The ledger and
    its terminal-completion discipline are shared with sequence execution. -/

namespace Koto.BranchExecution

open Sequence (Action Resource Result Control)
open Branch (Program Config Reply Typed)
open Execution (HostAllowed Flow retire retire_iff)

structure State where
  source : Config
  lifetime : Lifetime.State
  deriving DecidableEq, Repr

inductive Event where
  | host (event : Lifetime.Event)
  | poll (action : Action) (reply : Reply)
  deriving DecidableEq, Repr

def Event.replies : Event → List Reply
  | .host _ => []
  | .poll _ r => [r]

def Event.lifetimes : Event → List Lifetime.Event
  | .host e => [e]
  | .poll (.release r) reply => if reply.observation.control = .ok then [.release r] else []
  | .poll _ _ => []

inductive Step (loans : Lifetime.Loans) : State → Event → State → Prop where
  | host (allowed : HostAllowed loans c.state e) (step : Lifetime.Step loans l e next) :
      Step loans ⟨c, l⟩ (.host e) ⟨c, next⟩
  | commit (valid : a.Valid s next) (flow : Flow loans a l nextLife) :
      Step loans ⟨⟨.seq a p, s⟩, l⟩ (.poll a ⟨⟨progress, .ok⟩, value⟩) ⟨⟨p, next⟩, nextLife⟩
  | receive (valid : (Action.recv .bool).Valid s next) :
      Step loans ⟨⟨.receive yes no, s⟩, l⟩ (.poll (.recv .bool) ⟨⟨progress, .ok⟩, value⟩)
        ⟨⟨if value then yes else no, next⟩, l⟩
  | wait {ctrl : Control} (pending : ctrl ≠ .ok) :
      Step loans ⟨⟨.seq a p, s⟩, l⟩ (.poll a ⟨⟨progress, ctrl⟩, value⟩) ⟨⟨.seq a p, s⟩, l⟩
  | waitReceive {ctrl : Control} (pending : ctrl ≠ .ok) :
      Step loans ⟨⟨.receive yes no, s⟩, l⟩ (.poll (.recv .bool) ⟨⟨progress, ctrl⟩, value⟩)
        ⟨⟨.receive yes no, s⟩, l⟩

def advance (loans : Lifetime.Loans) (s : State) : Event → Option State
  | .host e =>
    if HostAllowed loans s.source.state e then
      (Lifetime.advance loans s.lifetime e).map (fun next => { s with lifetime := next })
    else none
  | .poll supplied reply =>
    match s.source.program with
    | .pure _ => none
    | .seq a rest =>
      if supplied = a then
        if reply.observation.control = .ok then do
          let next ← a.advance s.source.state
          let life ← retire loans a s.lifetime
          some ⟨⟨rest, next⟩, life⟩
        else some s
      else none
    | .receive yes no =>
      if supplied = .recv .bool then
        if reply.observation.control = .ok then
          ((Action.recv .bool).advance s.source.state).map fun next =>
            ⟨⟨if reply.value then yes else no, next⟩, s.lifetime⟩
        else some s
      else none

theorem advance_iff {loans : Lifetime.Loans} {s next : State} {e : Event} :
    advance loans s e = some next ↔ Step loans s e next := by
  constructor
  · intro accepted
    rcases s with ⟨⟨p, state⟩, life⟩
    cases e with
    | host e =>
      simp only [advance] at accepted
      split at accepted
      next allowed =>
        obtain ⟨after, found, rfl⟩ := Option.map_eq_some_iff.mp accepted
        exact .host allowed (Lifetime.advance_iff.mp found)
      next => contradiction
    | poll supplied reply =>
      rcases reply with ⟨⟨progress, ctrl⟩, value⟩
      cases p with
      | pure => simp [advance] at accepted
      | seq a rest =>
        by_cases same : supplied = a
        · subst supplied
          by_cases ok : ctrl = .ok
          · subst ctrl
            simp [advance, Option.bind_eq_some_iff] at accepted
            obtain ⟨after, action, nextLife, flow, eq⟩ := accepted
            cases eq
            exact .commit (Sequence.Action.advance_iff.mp action) (retire_iff.mp flow)
          · simp [advance, ok] at accepted
            cases accepted
            exact .wait ok
        · simp [advance, same] at accepted
      | receive yes no =>
        by_cases same : supplied = .recv .bool
        · subst supplied
          by_cases ok : ctrl = .ok
          · subst ctrl
            simp only [advance, ↓reduceIte] at accepted
            obtain ⟨after, action, rfl⟩ := Option.map_eq_some_iff.mp accepted
            exact .receive (Sequence.Action.advance_iff.mp action)
          · simp [advance, ok] at accepted
            cases accepted
            exact .waitReceive ok
        · simp [advance, same] at accepted
  · intro step
    cases step with
    | host allowed step => simp [advance, allowed, Lifetime.advance_iff.mpr step]
    | commit valid flow =>
      simp [advance, Sequence.Action.advance_iff.mpr valid, retire_iff.mpr flow]
    | receive valid => simp [advance, Sequence.Action.advance_iff.mpr valid]
    | wait pending => simp [advance, pending]
    | waitReceive pending => simp [advance, pending]

inductive Run (loans : Lifetime.Loans) : State → List Event → State → Prop where
  | nil : Run loans s [] s
  | cons : Step loans s e middle → Run loans middle rest last → Run loans s (e :: rest) last

def execute (loans : Lifetime.Loans) : State → List Event → Option State
  | s, [] => some s
  | s, e :: rest => (advance loans s e).bind (fun next => execute loans next rest)

theorem execute_iff {loans : Lifetime.Loans} {s last : State} {events : List Event} :
    execute loans s events = some last ↔ Run loans s events last := by
  induction events generalizing s with
  | nil =>
    simp only [execute, Option.some.injEq]
    constructor
    · intro same; subst last; exact .nil
    · intro run; cases run; rfl
  | cons e rest ih =>
    constructor
    · simp only [execute, Option.bind_eq_some_iff]
      rintro ⟨next, step, run⟩
      exact .cons (advance_iff.mp step) (ih.mp run)
    · intro run
      cases run with
      | cons step run => simp [execute, advance_iff.mpr step, ih.mpr run]

theorem Step.source_run {loans : Lifetime.Loans} {s next : State} {e : Event}
    (step : Step loans s e next) : Branch.Run s.source e.replies next.source := by
  cases step with
  | host => exact .nil
  | commit valid => exact .cons (.commit valid) .nil
  | receive valid => exact .cons (.receive valid) .nil
  | wait pending => exact .cons (.wait (by intro v h; cases h) pending) .nil
  | waitReceive pending => exact .cons (.wait (by intro v h; cases h) pending) .nil

theorem Step.lifetime_run {loans : Lifetime.Loans} {s next : State} {e : Event}
    (step : Step loans s e next) : Lifetime.Run loans s.lifetime e.lifetimes next.lifetime := by
  cases step with
  | host _ step => exact .cons step .nil
  | @commit a _ _ _ _ _ _ _ valid flow =>
    cases a with
    | release => exact .cons flow .nil
    | send => cases flow; exact .nil
    | recv => cases flow; exact .nil
    | close => cases flow; exact .nil
  | receive => exact .nil
  | @wait a _ _ _ _ _ ctrl pending =>
    cases a <;> simp [Event.lifetimes, pending] <;> exact .nil
  | waitReceive => exact .nil

theorem Run.source_run {loans : Lifetime.Loans} {s last : State} {events : List Event}
    (run : Run loans s events last) :
    Branch.Run s.source (events.flatMap Event.replies) last.source := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact step.source_run.append ih

theorem Run.lifetime_run {loans : Lifetime.Loans} {s last : State} {events : List Event}
    (run : Run loans s events last) :
    Lifetime.Run loans s.lifetime (events.flatMap Event.lifetimes) last.lifetime := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact Execution.lifetime_append step.lifetime_run ih

def Owned (loans : Lifetime.Loans) (s : State) : Prop :=
  ∀ q ∈ s.lifetime.live, ∀ r ∈ loans q, r ∈ s.source.state.owned

theorem Step.preserves_owned {loans : Lifetime.Loans} {s next : State} {e : Event}
    (step : Step loans s e next) (owned : Owned loans s) : Owned loans next := by
  cases step with
  | host allowed step =>
    cases step with
    | admit =>
      intro q member r loan
      rcases List.mem_cons.mp member with rfl | member
      · exact allowed r loan
      · exact owned q member r loan
    | result => exact owned
    | cancel => exact owned
    | @cqe q s more pending =>
      intro k member r loan
      cases more with
      | true => exact owned k member r loan
      | false => exact owned k (List.mem_filter.mp member).1 r loan
    | release => cases allowed
  | wait => exact owned
  | waitReceive => exact owned
  | receive valid => cases valid; exact owned
  | commit valid flow =>
    cases valid with
    | @release rs released session authority =>
      cases flow with
      | release clear fresh =>
        intro q member r loan
        have different : r ≠ released := by intro same; subst r; exact clear q member loan
        exact (List.mem_erase_of_ne different).mpr (owned q member r loan)
    | send => cases flow; exact owned
    | recv => cases flow; exact owned
    | close => cases flow; exact owned

theorem Run.preserves_owned {loans : Lifetime.Loans} {s last : State} {events : List Event}
    (run : Run loans s events last) (owned : Owned loans s) : Owned loans last := by
  induction run with
  | nil => exact owned
  | cons step _ ih => exact ih (step.preserves_owned owned)

theorem checked_execution_preserves {loans : Lifetime.Loans} {p : Program}
    {s : Sequence.State} {out : Result} {events : List Event} {last : State}
    (accepted : Branch.check p s = some out)
    (run : Run loans ⟨⟨p, s⟩, {}⟩ events last) :
    last.source.state.WF ∧ Typed last.source.program last.source.state out ∧
    Lifetime.Safe loans last.lifetime ∧ Lifetime.WellFormed last.lifetime ∧ Owned loans last := by
  obtain ⟨wf, typed⟩ := Branch.check_iff.mp accepted
  obtain ⟨wf', typed'⟩ := run.source_run.preserves wf typed
  exact ⟨wf', typed', run.lifetime_run.preserves_safe (Lifetime.initial_safe loans),
    run.lifetime_run.preserves_wellFormed Lifetime.initial_wellFormed,
    run.preserves_owned (by simp [Owned])⟩

theorem source_release_clear {loans : Lifetime.Loans} {s next : State}
    {r : Resource} {progress : Nat} {value : Bool}
    (step : Step loans s (.poll (.release r) ⟨⟨progress, .ok⟩, value⟩) next) :
    Lifetime.Clear loans s.lifetime r := by
  cases step with
  | commit _ flow => cases flow with | release clear _ => exact clear
  | wait pending => exact False.elim (pending rfl)

theorem release_requires_terminal {loans : Lifetime.Loans} {s middle last : State}
    {events : List Event} {q : Lifetime.Key} {r : Resource} {progress : Nat} {value : Bool}
    (run : Run loans s events middle) (live : q ∈ s.lifetime.live) (loan : r ∈ loans q)
    (release : Step loans middle (.poll (.release r) ⟨⟨progress, .ok⟩, value⟩) last) :
    Lifetime.Event.cqe q false ∈ events.flatMap Event.lifetimes := by
  apply Classical.byContradiction
  intro absent
  exact source_release_clear release q (run.lifetime_run.keeps_live live absent) loan

theorem Run.poll_bound {loans : Lifetime.Loans} {first last : State} {events : List Event}
    (run : Run loans first events last) {limit remaining : Nat}
    (accepted : Sequence.pollBudget limit limit
      ((events.flatMap Event.replies).map Reply.observation) = some remaining) :
    (events.flatMap Event.replies).length ≤ first.source.program.depth * (limit + 1) :=
  run.source_run.poll_bound accepted

end Koto.BranchExecution
