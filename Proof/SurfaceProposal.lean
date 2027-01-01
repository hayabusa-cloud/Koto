import Proof.EditWitness
import Proof.SurfaceEdit

/-! Diagnose edits at a source checkpoint. A distinguishing history is a
    common continuation of the two runs up to the first different offer or return. -/
namespace Koto.Surface

open EndpointBehavior (normal)
open EditWitness (shortest view Witness)

inductive Decision where
  | invalid
  | contract (actual : Sequence.Result)
  | keep
  | change (witness : Witness)

def diagnose (reserved : List String) (out : Sequence.Result) (c : Config)
    (loans : Lifetime.Loans) (l : Lifetime.State) (p : Program) : Decision :=
  match infer reserved p (scope c.env) c.state with
  | none => .invalid
  | some actual =>
    if actual = out then
      match behavior c.program c.env, behavior p c.env with
      | some a, some b =>
        if a = b then .keep
        else match shortest loans l a b with
          | some w => .change w
          | none => .keep
      | _, _ => .invalid
    else .contract actual

def Distinguishes (loans : Lifetime.Loans) (l : Lifetime.State) (c d : Config) (w : Witness) : Prop :=
  w.original ≠ w.proposed ∧
  (∃ t k, Observes loans c l w.events w.original t k ∧
    Observes loans d l w.events w.proposed t k) ∧
  ∀ es : List BranchExecution.Event, es.length < w.events.length →
    ∀ f t k, Observes loans c l es f t k ↔ Observes loans d l es f t k

def Decision.Spec (reserved : List String) (out : Sequence.Result) (c : Config)
    (loans : Lifetime.Loans) (l : Lifetime.State) (p : Program) : Decision → Prop
  | .invalid => infer reserved p (scope c.env) c.state = none
  | .contract actual => Typed reserved (scope c.env) p c.state actual ∧ actual ≠ out
  | .keep => acceptsEdit reserved out c p = true
  | .change w => Typed reserved (scope c.env) p c.state out ∧
    acceptsEdit reserved out c p = false ∧ Distinguishes loans l c (edited c p) w

variable {reserved : List String} {out : Sequence.Result} {c : Config}
  {loans : Lifetime.Loans} {l : Lifetime.State} {p : Program}

private theorem normalized (b) : normal (normal b) = normal b := by
  apply EndpointBehavior.normal_iff_tests.mpr
  intro bits
  induction bits generalizing b with
  | nil => exact EndpointBehavior.frontier_normal b
  | cons bit bits ih => simp only [EndpointBehavior.observe,EndpointBehavior.next_normal,ih]

private theorem observed (sp : Specializes c.program c.env b) :
    Observes loans c l es f t k ↔ view loans (normal b) c.state l es = some (f,t,k) := by
  rw [sp.observations, EditWitness.view_iff]
  exact EndpointBehavior.physical_equivalent (normalized b).symm es f t k

private theorem explains (left : Specializes c.program c.env a) (right : Specializes p c.env b)
    (typed : Branch.Typed (normal a) c.state out) (wf : c.state.WF)
    (fresh : EndpointBehavior.Fresh c.state l) (nd : l.live.Nodup)
    (found : shortest loans l (normal a) (normal b) = some w) :
    Distinguishes loans l c (edited c p) w := by
  have proj : Specializes (edited c p).program (edited c p).env b := by
    rw [← specialize_iff]
    simp only [edited,ClosedContinuation.project_eq,specialize_complete right]
  obtain ⟨ne,t,k,u,v⟩ := EditWitness.shortest_sound typed wf fresh nd found
  refine ⟨ne,⟨t,k,(observed left).mpr u,(observed proj).mpr v⟩,?_⟩
  intro es shorter f s life
  rw [observed left,observed proj]
  change _ ↔ view loans (normal b) c.state l es = _
  by_cases eq : view loans (normal a) c.state l es = view loans (normal b) c.state l es
  · rw [eq]
  obtain ⟨x,h,le⟩ := EditWitness.shortest_minimal nd eq
  cases Option.some.inj (h.symm.trans found)
  exact False.elim (Nat.not_lt_of_ge le shorter)

/-- The body is checked in the actual saved context, including unchosen arms.
    Every shorter history has the same observations on both named programs. -/
theorem diagnose_spec (ok : Checked reserved out c) (fresh : EndpointBehavior.Fresh c.state l)
    (nd : l.live.Nodup) (loans : Lifetime.Loans) (p : Program) :
    (diagnose reserved out c loans l p).Spec reserved out c loans l p := by
  cases h : infer reserved p (scope c.env) c.state with
  | none => simp [diagnose,h,Decision.Spec]
  | some actual =>
    have typed := infer_sound h
    by_cases eq : actual = out
    · subst actual
      obtain ⟨a,left⟩ := ok.2.specializable (scope_models _)
      obtain ⟨b,right⟩ := typed.specializable (scope_models _)
      have ta := EndpointBehavior.typed_of_equal (normalized a).symm
        (ok.2.specializes (scope_models _) left)
      simp only [diagnose,h,behavior_eq,specialize_complete left,specialize_complete right,
        Option.map_some,ite_true]
      by_cases same : normal a = normal b
      · simp [same,Decision.Spec,acceptsEdit,h,behavior_eq,specialize_complete left,
          specialize_complete right]
      · rw [ite_eq_right same]
        cases found : shortest loans l (normal a) (normal b) with
        | none =>
          have eq := (EditWitness.shortest_none_iff ta ok.1 fresh nd).mp found
          rw [normalized,normalized] at eq
          exact False.elim (same eq)
        | some w =>
          refine ⟨typed,?_,explains left right ta ok.1 fresh nd found⟩
          simp [acceptsEdit,h,behavior_eq,specialize_complete left,specialize_complete right,same]
    · simp only [diagnose,h,ite_eq_right eq,Decision.Spec]
      exact ⟨typed,eq⟩

theorem Decision.Spec.keep_iff {d : Decision} (h : d.Spec reserved out c loans l p) :
    d = .keep ↔ acceptsEdit reserved out c p = true := by
  cases d <;> simp only [Spec] at h
  · simp [acceptsEdit,h]
  · simp [acceptsEdit,infer_complete h.1,h.2]
  · simp [h]
  · simp [h.2.1]

end Koto.Surface
