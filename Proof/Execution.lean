import Proof.Lowering
import Proof.Lifetime

/-! Coupled finite source execution and host loans. Host observations stutter
    the source; source release is the only way to retire resource authority. -/

namespace Koto.Execution

open Sequence (Action Program Config Observation Control Resource Result Typed)

structure State where
  source : Config
  lifetime : Lifetime.State
  deriving DecidableEq, Repr

inductive Event where
  | host (event : Lifetime.Event)
  | poll (action : Action) (observation : Observation)
  deriving DecidableEq, Repr

def Event.observations : Event → List Observation
  | .host _ => []
  | .poll _ o => [o]

def Event.lifetimes : Event → List Lifetime.Event
  | .host e => [e]
  | .poll (.release r) o => if o.control = .ok then [.release r] else []
  | .poll _ _ => []

def HostAllowed (loans : Lifetime.Loans) (s : Sequence.State) : Lifetime.Event → Prop
  | .admit q => ∀ r ∈ loans q, r ∈ s.owned
  | .release _ => False
  | _ => True

instance (loans : Lifetime.Loans) (s : Sequence.State) (e : Lifetime.Event) :
    Decidable (HostAllowed loans s e) := by
  cases e <;> simp only [HostAllowed] <;> infer_instance

def Flow (loans : Lifetime.Loans) (a : Action) (before after : Lifetime.State) : Prop :=
  match a with
  | .release r => Lifetime.Step loans before (.release r) after
  | _ => after = before

def retire (loans : Lifetime.Loans) (a : Action) (s : Lifetime.State) : Option Lifetime.State :=
  match a with
  | .release r => Lifetime.advance loans s (.release r)
  | _ => some s

theorem retire_iff {loans : Lifetime.Loans} {a : Action} {s next : Lifetime.State} :
    retire loans a s = some next ↔ Flow loans a s next := by
  cases a with
  | release r =>
    exact (Lifetime.advance_iff (loans := loans) (s := s) (next := next) (event := .release r))
  | send => simp [retire, Flow, eq_comm]
  | recv => simp [retire, Flow, eq_comm]
  | close => simp [retire, Flow, eq_comm]

inductive Step (loans : Lifetime.Loans) : State → Event → State → Prop where
  | host (allowed : HostAllowed loans c.state e) (step : Lifetime.Step loans l e next) :
      Step loans ⟨c, l⟩ (.host e) ⟨c, next⟩
  | commit (valid : a.Valid s next) (flow : Flow loans a l nextLife) :
      Step loans ⟨⟨.seq a p, s⟩, l⟩ (.poll a ⟨progress, .ok⟩) ⟨⟨p, next⟩, nextLife⟩
  | wait {ctrl : Control} (pending : ctrl ≠ .ok) :
      Step loans ⟨⟨.seq a p, s⟩, l⟩ (.poll a ⟨progress, ctrl⟩) ⟨⟨.seq a p, s⟩, l⟩

def advance (loans : Lifetime.Loans) (s : State) : Event → Option State
  | .host e =>
    if HostAllowed loans s.source.state e then
      (Lifetime.advance loans s.lifetime e).map (fun next => { s with lifetime := next })
    else none
  | .poll supplied o =>
    match s.source.program with
    | .pure _ => none
    | .seq a rest =>
      if supplied = a then
        if o.control = .ok then do
          let next ← a.advance s.source.state
          let life ← retire loans a s.lifetime
          some ⟨⟨rest, next⟩, life⟩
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
      · rename_i allowed
        cases found : Lifetime.advance loans life e with
        | none => simp [found] at accepted
        | some after =>
          simp only [found, Option.map_some, Option.some.injEq] at accepted
          cases accepted
          exact .host allowed (Lifetime.advance_iff.mp found)
      · contradiction
    | poll supplied o =>
      rcases o with ⟨progress, ctrl⟩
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
  · intro step
    cases step with
    | host allowed step => simp [advance, allowed, Lifetime.advance_iff.mpr step]
    | commit valid flow =>
      simp [advance, Sequence.Action.advance_iff.mpr valid, retire_iff.mpr flow]
    | wait pending => simp [advance, pending]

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
    (step : Step loans s e next) : Sequence.Run s.source e.observations next.source := by
  cases step with
  | host => exact .nil
  | commit valid => exact .cons (.commit valid) .nil
  | wait pending => exact .cons (.wait pending) .nil

theorem lifetime_append {loans : Lifetime.Loans} {s middle last : Lifetime.State}
    {xs ys : List Lifetime.Event} (left : Lifetime.Run loans s xs middle)
    (right : Lifetime.Run loans middle ys last) : Lifetime.Run loans s (xs ++ ys) last := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

theorem Step.lifetime_run {loans : Lifetime.Loans} {s next : State} {e : Event}
    (step : Step loans s e next) : Lifetime.Run loans s.lifetime e.lifetimes next.lifetime := by
  cases step with
  | host _ step => exact .cons step .nil
  | @commit a _ _ _ _ _ _ valid flow =>
    cases a with
    | release => exact .cons flow .nil
    | send => cases flow; exact .nil
    | recv => cases flow; exact .nil
    | close => cases flow; exact .nil
  | @wait a _ _ _ _ ctrl pending =>
    cases a <;> simp [Event.lifetimes, pending] <;> exact .nil

theorem Run.source_run {loans : Lifetime.Loans} {s last : State} {events : List Event}
    (run : Run loans s events last) :
    Sequence.Run s.source (events.flatMap Event.observations) last.source := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact step.source_run.append ih

theorem Run.lifetime_run {loans : Lifetime.Loans} {s last : State} {events : List Event}
    (run : Run loans s events last) :
    Lifetime.Run loans s.lifetime (events.flatMap Event.lifetimes) last.lifetime := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact lifetime_append step.lifetime_run ih

/-- Every live host loan is backed by current source authority. -/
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
    (accepted : Sequence.check p s = some out)
    (run : Run loans ⟨⟨p, s⟩, {}⟩ events last) :
    last.source.state.WF ∧ Typed last.source.program last.source.state out ∧
    Lifetime.Safe loans last.lifetime ∧ Lifetime.WellFormed last.lifetime ∧ Owned loans last := by
  obtain ⟨wf, typed⟩ := Sequence.checked_run_preserves accepted run.source_run
  exact ⟨wf, typed, run.lifetime_run.preserves_safe (Lifetime.initial_safe loans),
    run.lifetime_run.preserves_wellFormed Lifetime.initial_wellFormed,
    run.preserves_owned (by simp [Owned])⟩

theorem Run.lowered {loans : Lifetime.Loans} {p : Program} {s : Sequence.State}
    {events : List Event} {last : State} (run : Run loans ⟨⟨p, s⟩, {}⟩ events last) :
    ∃ target, Sequence.MachineRun (Sequence.start p s)
      (events.flatMap Event.observations) target ∧ target.view = last.source :=
  Sequence.source_machine_run run.source_run (Sequence.start_view p s)

theorem source_release_clear {loans : Lifetime.Loans} {s next : State}
    {r : Resource} {progress : Nat}
    (step : Step loans s (.poll (.release r) ⟨progress, .ok⟩) next) :
    Lifetime.Clear loans s.lifetime r := by
  cases step with
  | commit _ flow => cases flow with | release clear _ => exact clear
  | wait pending => exact False.elim (pending rfl)

theorem release_requires_terminal {loans : Lifetime.Loans} {s middle last : State}
    {events : List Event} {q : Lifetime.Key} {r : Resource} {progress : Nat}
    (run : Run loans s events middle) (live : q ∈ s.lifetime.live) (loan : r ∈ loans q)
    (release : Step loans middle (.poll (.release r) ⟨progress, .ok⟩) last) :
    Lifetime.Event.cqe q false ∈ events.flatMap Event.lifetimes := by
  by_cases present : Lifetime.Event.cqe q false ∈ events.flatMap Event.lifetimes
  · exact present
  · exact False.elim (source_release_clear release q (run.lifetime_run.keeps_live live present) loan)

namespace Examples

def buffer : Resource := ⟨.buffer, 0⟩
def key : Lifetime.Key := ⟨7, 1⟩
def loans (_ : Lifetime.Key) : List Resource := [buffer]
def initial : State := ⟨⟨.seq (.release buffer) (.pure .unit), ⟨[buffer], none⟩⟩, {}⟩
def release : Event := .poll (.release buffer) ⟨0, .ok⟩

theorem early_source_release_rejected :
    execute loans initial [.host (.admit key), release] = none := by decide

theorem terminal_source_release_accepted :
    (execute loans initial [.host (.admit key), .host (.cqe key false), release]).isSome = true := by decide

theorem hidden_host_release_rejected :
    advance loans initial (.host (.release buffer)) = none := by decide

theorem unowned_admission_rejected :
    advance loans { initial with source := ⟨.pure .unit, ⟨[], none⟩⟩ } (.host (.admit key)) = none := by decide

def returning : State :=
  ⟨⟨.seq (.send (.bool true)) (.pure .unit), ⟨[buffer], some (.send .bool .end)⟩⟩, {}⟩

theorem return_keeps_live_loan :
    execute loans returning [.host (.admit key), .poll (.send (.bool true)) ⟨1, .ok⟩] =
      some ⟨⟨.pure .unit, ⟨[buffer], some .end⟩⟩, { issued := [key], live := [key] }⟩ := by decide

end Examples
end Koto.Execution
