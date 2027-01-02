import Proof.SourceReduction

/-! Reflection as well as simulation. The executable inspector cannot
    take an extra silent step, invent an action or skip a delimiter. -/
namespace Koto.SourceEntry
open Kernel
variable {V : Type} {I : Interface V} {D : Definitions V} {X : Port V}

theorem Seen.lower (h : Seen I D p e ks) :
    match e with
    | .question o v => Exposed D.lower p.lower o v (ks.map Wrapper.lower)
    | .io a => Offer p.lower a (ks.map Wrapper.lower) := by
  induction h with
  | perform r => exact Exposed.perform r
  | action => exact Offer.action
  | @bind _ e _ _ _ ih | @map _ e _ _ _ _ ih =>
    cases e with
    | question => exact Exposed.bind ih
    | io => exact Offer.bind ih
  | @thenDo _ e _ _ _ ih =>
    cases e <;> simp only [List.map,Wrapper.lower,Body.lower,Body.sub_lower]
    · exact Exposed.bind ih
    · exact Offer.bind ih
  | @handle _ e _ h _ pass ih =>
    cases e with
    | io => exact Offer.handle ih
    | question o =>
      apply Exposed.forward ih
      change (D.boundary h).lower.lookup o = none
      rw [Boundary.arm_lower _ (I.region h).outside.result]
      change lookup I D h o = none at pass
      unfold lookup at pass
      rw [pass]; rfl

theorem fill_lower (A : SortOf V) (ks : List (Wrapper V)) (c : ClauseBody V) :
    (fill A ks c).lower = c.lower.fill (ks.map Wrapper.lower) := by
  induction c <;> simp only [fill,Body.lower,ClauseBody.lower,Clause.fill,surround_lower, *]

theorem discard (p : Body V) (v : V) :
    (p.lower.sub (weakenBy 1)).sub (single v) = p.lower := by
  rw [compose]
  change p.lower.sub Atom.var = p.lower
  rw [← Body.sub_lower,Body.sub_id]

theorem Contract.lower (r : Contract I D p q) : Step D.lower p.lower q.lower := by
  induction r with
  | letIn read | pureBind read => rw [Body.sub_lower]; exact .beta read
  | pureMap read => exact .beta read
  | @pureThen v _ _ q read =>
    have b : Step D.lower (.bind (.ret _) (q.lower.sub (weakenBy 1)))
        ((q.lower.sub (weakenBy 1)).sub (single v)) := .beta read
    rwa [discard] at b
  | branch read => rw [apply_ite Body.lower]; exact .branch read
  | call read => rw [Body.sub_lower]; exact .call read
  | eval read step => exact .runPure read step
  | result read value => exact .pureValue read value
  | finish read => rw [Body.sub_lower,Boundary.ret_lower]; exact .finish read
  | @capture p o v ks h m c seen hit =>
    have arm : (D.lower.handler h).lookup o = some (m,c.lower) := by
      change (D.boundary h).lower.lookup o = _
      rw [Boundary.arm_lower _ (I.region h).outside.result]
      exact congrArg (Option.map fun a => (a.1,a.2.lower)) hit
    have stack : (reinstall m h ks).map Wrapper.lower = Kernel.capture m h (ks.map Wrapper.lower) :=
      by cases m <;> rfl
    rw [fill_lower,ClauseBody.sub_lower,stack]
    exact .capture seen.lower arm
  | bind _ ih | map _ ih | thenDo _ ih => exact .bind ih
  | handle _ ih => exact .handle ih

/-- The four observable alternatives before lowering. In particular
    saving a question preserves the whole source continuation. -/
inductive DecisionOf (I : Interface V) (D : Definitions V) : Body V → Decision V → Prop where
  | done : a.read = some v → DecisionOf I D (.pure a A) (.done v)
  | next : Contract I D p q → DecisionOf I D p (.next q.lower)
  | save : Seen I D p (.question o v) ks → DecisionOf I D p (.save o v (ks.map Wrapper.lower))
  | io : Seen I D p (.io a) ks → DecisionOf I D p (.action a (ks.map Wrapper.lower))

theorem DecisionOf.exact (d : DecisionOf I D p z) : inspect D.lower p.lower = z := by
  cases d with
  | done r => simp only [Body.lower,inspect,r]
  | next h => exact h.lower.inspect
  | save h => exact Exposed.inspect h.lower
  | io h => exact Offer.inspect h.lower

theorem inspect_iff (d : Derive I [] s p X) :
    inspect D.lower p.lower = z ↔ DecisionOf I D p z := by
  refine ⟨?_,DecisionOf.exact⟩
  rintro rfl
  suffices ∃ w, DecisionOf I D p w by
    obtain ⟨w,h⟩ := this
    rw [h.exact]; exact h
  cases progress D d with
  | done read => exact ⟨_,.done read⟩
  | step r => exact ⟨_,.next r⟩
  | @signal _ e _ r => cases e; exact ⟨_,.save r⟩; exact ⟨_,.io r⟩

theorem reflects (d : Derive I [] s p X) :
    Step D.lower p.lower q ↔ ∃ r, Contract I D p r ∧ r.lower = q := by
  constructor
  · intro step
    cases (inspect_iff d).mp step.inspect with
    | next r => exact ⟨_,r,rfl⟩
  · rintro ⟨_,r,rfl⟩; exact r.lower

end Koto.SourceEntry
