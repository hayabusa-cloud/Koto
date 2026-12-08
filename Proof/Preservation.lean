import Proof.Core

namespace Koto.Sequence

theorem Action.advance_sound {a : Action} {s next : State}
    (h : a.advance s = some next) : a.Valid s next := by
  rcases s with ⟨rs, session⟩
  cases a with
  | release r =>
    simp only [Action.advance] at h
    split at h
    next owned =>
      cases Option.some.inj h
      exact .release owned
    next => contradiction
  | send v =>
    cases session with
    | none => simp [Action.advance] at h
    | some session =>
      cases session with
      | «end» => simp [Action.advance] at h
      | recv _ _ => simp [Action.advance] at h
      | send t rest =>
        simp only [Action.advance] at h
        split at h
        next same =>
          subst t
          cases Option.some.inj h
          exact .send
        next => contradiction
  | recv t =>
    cases session with
    | none => simp [Action.advance] at h
    | some session =>
      cases session with
      | «end» => simp [Action.advance] at h
      | send _ _ => simp [Action.advance] at h
      | recv u rest =>
        simp only [Action.advance] at h
        split at h
        next same =>
          subst u
          cases Option.some.inj h
          exact .recv
        next => contradiction
  | close =>
    cases session with
    | none => simp [Action.advance] at h
    | some session =>
      cases session with
      | «end» =>
        simp only [Action.advance] at h
        cases Option.some.inj h
        exact .close
      | send _ _ => simp [Action.advance] at h
      | recv _ _ => simp [Action.advance] at h

theorem Action.advance_complete {a : Action} {s next : State}
    (h : a.Valid s next) : a.advance s = some next := by
  cases h <;> simp_all [Action.advance]

theorem Action.advance_iff {a : Action} {s next : State} :
    a.advance s = some next ↔ a.Valid s next :=
  ⟨Action.advance_sound, Action.advance_complete⟩

theorem Action.Valid.deterministic {a : Action} {s first second : State}
    (h₁ : a.Valid s first) (h₂ : a.Valid s second) : first = second :=
  Option.some.inj ((Action.advance_complete h₁).symm.trans
    (Action.advance_complete h₂))

theorem Action.Valid.no_mint {a : Action} {s next : State}
    (h : a.Valid s next) : next.owned ⊆ s.owned := by
  cases h with
  | release => exact List.erase_subset
  | send => exact fun _ mem => mem
  | recv => exact fun _ mem => mem
  | close => exact fun _ mem => mem

theorem Action.Valid.preserves_wf {a : Action} {s next : State}
    (h : a.Valid s next) (wf : s.WF) : next.WF := by
  cases h with
  | release => exact List.Nodup.erase _ wf
  | send => exact wf
  | recv => exact wf
  | close => exact wf

theorem Action.Valid.release_consumed {r : Resource} {s next : State}
    (h : Action.Valid (.release r) s next) (wf : s.WF) : r ∉ next.owned := by
  cases h
  exact List.Nodup.not_mem_erase wf

theorem Action.Valid.release_requires {r : Resource} {s next : State}
    (h : Action.Valid (.release r) s next) : r ∈ s.owned := by
  cases h with
  | release owned => exact owned

theorem infer_sound {p : Program} {s : State} {out : Result}
    (h : infer p s = some out) : Typed p s out := by
  induction p generalizing s with
  | pure v =>
    simp only [infer] at h
    cases Option.some.inj h
    exact .pure
  | seq a p ih =>
    obtain ⟨mid, action, tail⟩ := Option.bind_eq_some_iff.mp h
    exact .seq (Action.advance_sound action) (ih tail)

theorem infer_complete {p : Program} {s : State} {out : Result}
    (h : Typed p s out) : infer p s = some out := by
  induction h with
  | pure => rfl
  | seq action _ ih => simp [infer, Action.advance_complete action, ih]

theorem check_iff {p : Program} {s : State} {out : Result} :
    check p s = some out ↔ s.WF ∧ Typed p s out := by
  unfold check
  split
  next wf =>
    constructor
    · exact fun h => ⟨wf, infer_sound h⟩
    · exact fun h => infer_complete h.2
  next notWF =>
    constructor
    · intro h; contradiction
    · intro h; exact False.elim (notWF h.1)

theorem Step.preserves_typing {c next : Config} {o : Observation} {out : Result}
    (step : Step c o next) (typed : Typed c.program c.state out) :
    Typed next.program next.state out := by
  cases step with
  | commit action =>
    cases typed with
    | seq planned tail =>
      cases planned.deterministic action
      exact tail
  | wait => exact typed

theorem Step.preserves_wf {c next : Config} {o : Observation}
    (step : Step c o next) (wf : c.state.WF) : next.state.WF := by
  cases step with
  | commit action => exact action.preserves_wf wf
  | wait => exact wf

theorem Step.no_mint {c next : Config} {o : Observation}
    (step : Step c o next) : next.state.owned ⊆ c.state.owned := by
  cases step with
  | commit action => exact action.no_mint
  | wait => exact fun _ mem => mem

theorem Step.noncommitting {c next : Config} {o : Observation}
    (step : Step c o next) (pending : o.control ≠ .ok) : next = c := by
  cases step with
  | commit => exact False.elim (pending rfl)
  | wait => rfl

theorem Run.preserves_typing {c last : Config} {os : List Observation} {out : Result}
    (run : Run c os last) :
    Typed c.program c.state out → Typed last.program last.state out := by
  induction run with
  | nil => exact id
  | cons step _ ih => exact fun h => ih (step.preserves_typing h)

theorem Run.preserves_wf {c last : Config} {os : List Observation}
    (run : Run c os last) : c.state.WF → last.state.WF := by
  induction run with
  | nil => exact id
  | cons step _ ih => exact fun h => ih (step.preserves_wf h)

theorem Run.no_mint {c last : Config} {os : List Observation}
    (run : Run c os last) : last.state.owned ⊆ c.state.owned := by
  induction run with
  | nil => exact fun _ mem => mem
  | cons step _ ih => exact fun _ mem => step.no_mint (ih mem)

theorem checked_run_preserves {p : Program} {s : State} {out : Result}
    {os : List Observation} {last : Config}
    (accepted : check p s = some out) (run : Run ⟨p, s⟩ os last) :
    last.state.WF ∧ Typed last.program last.state out := by
  obtain ⟨wf, typed⟩ := check_iff.mp accepted
  exact ⟨run.preserves_wf wf, run.preserves_typing typed⟩

theorem released_stays_absent {r : Resource} {s next : State}
    {p : Program} {os : List Observation} {last : Config}
    (wf : s.WF) (released : Action.Valid (.release r) s next)
    (run : Run ⟨p, next⟩ os last) : r ∉ last.state.owned := by
  intro mem
  exact released.release_consumed wf (run.no_mint mem)

theorem no_double_release {r : Resource} {s next after : State}
    {p : Program} {os : List Observation} {last : Config}
    (wf : s.WF) (released : Action.Valid (.release r) s next)
    (run : Run ⟨p, next⟩ os last) :
    ¬Action.Valid (.release r) last.state after := by
  intro again
  have absent := released_stays_absent wf released run
  exact absent again.release_requires

theorem successful_completion {p : Program} {s : State} {out : Result}
    (typed : Typed p s out) :
    ∃ v os, v.type = out.type ∧ Run ⟨p, s⟩ os ⟨.pure v, out.state⟩ ∧
      os.length = p.actions ∧ ∀ o ∈ os, o.control = .ok := by
  induction typed with
  | pure => exact ⟨_, [], rfl, .nil, rfl, by simp⟩
  | seq action _ ih =>
    obtain ⟨v, os, valueType, run, count, controls⟩ := ih
    refine ⟨v, ⟨0, .ok⟩ :: os, valueType, .cons (.commit action) run, ?_, ?_⟩
    · simp [Program.actions, count]
    · simp_all

theorem Session.dual_involutive (s : Session) : s.dual.dual = s := by
  induction s <;> simp_all [Session.dual]

theorem control_does_not_determine_progress (c : Control) :
    ∃ first second : Observation,
      first.control = c ∧ second.control = c ∧ first ≠ second := by
  refine ⟨⟨0, c⟩, ⟨1, c⟩, rfl, rfl, ?_⟩
  intro same
  have impossible := congrArg Observation.progress same
  contradiction

end Koto.Sequence
