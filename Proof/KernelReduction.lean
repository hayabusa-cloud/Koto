import Proof.KernelCapture

/-! Ordinary closed reduction. A typed return, a step, an outward request
    and an offered physical action are distinct cases. A request under a
    matching handler takes a step instead of escaping. -/
namespace Koto.Kernel
open Sequence (State Action)
variable {V : Type} {I : Interface V} {P : Program V}

/-- A physical action passes all generic delimiters. -/
inductive Offer : Term V → Action → Stack V → Prop where
  | action : Offer (.action a) a []
  | bind : Offer p a ks → Offer (.bind p q) a (.bind q :: ks)
  | handle : Offer p a ks → Offer (.handle h p) a (.handler h :: ks)

theorem Offer.cut (seen : Offer p a ks) (typed : Typed I [] d s p A t) :
    ∃ u, a.Valid s u ∧ Hole I ks (I.reply a) u ⟨d,A,t⟩ := by
  induction seen generalizing d s A t with
  | action =>
    cases typed with
    | action ok => exact ⟨_,ok,fun _ _ ty => .ret ty⟩
  | bind _ ih =>
    cases typed with
    | bind m n =>
      obtain ⟨_,ok,hole⟩ := ih m
      exact ⟨_,ok,fun Γ x ty => .bind (hole Γ x ty) (n.append Γ)⟩
  | handle _ ih =>
    cases typed with
    | handle m sub =>
      obtain ⟨_,ok,hole⟩ := ih m
      exact ⟨_,ok,fun Γ x ty => .handle (hole Γ x ty) sub⟩

theorem Offer.commit (checked : CheckedFor I P body) (seen : Offer p a ks)
    (typed : Typed I [] d s p A t) (advance : a.advance s = some next) (b : Bool) :
    Typed I [] d next (plug ks (.ret (.lit (P.reply a b)))) A t := by
  obtain ⟨_,step,hole⟩ := seen.cut typed
  cases Option.some.inj ((Sequence.Action.advance_iff.mpr step).symm.trans advance)
  exact hole [] _ (.lit (checked.reply a b))

/-- No typing, policy admission or well-formedness test in this relation. -/
inductive Step (P : Program V) : Term V → Term V → Prop where
  | call : a.read = some v → Step P (.call f a) ((P.code (f v)).sub (single v))
  | runPure : xs.close e = some z → RecursiveFunctions.Step z f →
      Step P (.runPure e xs) (.eval f)
  | pureValue : xs.close e = some z → RecursiveFunctions.Value z →
      Step P (.runPure e xs) (.ret (.lit (P.pureValue z)))
  | branch : a.read = some v →
      Step P (.branch b a p q) (if b v then p else q)
  | bind : Step P p q → Step P (.bind p k) (.bind q k)
  | beta : a.read = some v → Step P (.bind (.ret a) k) (k.sub (single v))
  | handle : Step P p q → Step P (.handle h p) (.handle h q)
  | finish : a.read = some v →
      Step P (.handle h (.ret a)) ((P.handler h).onReturn.sub (single v))
  | capture : Exposed P p o v ks → (P.handler h).lookup o = some (m,c) →
      Step P (.handle h p) ((c.sub (single v)).fill (Kernel.capture m h ks))

theorem Step.eval (h : RecursiveFunctions.Step e f) : Step P (.eval e) (.eval f) :=
  .runPure rfl h

theorem Step.value (h : RecursiveFunctions.Value e) :
    Step P (.eval e) (.ret (.lit (P.pureValue e))) := .pureValue rfl h

inductive First : Sequence.Session → Action → Prop where
  | send : First (.send v.type w) (.send v)
  | recv : First (.recv ty w) (.recv ty)

/-- Only an explicit cyclic interface can reopen a session. At such a
    cut the next transfer is already exposed, even under a delimiter. -/
inductive Entry : Option Sequence.Session → State → State → Term V → Prop where
  | same : Entry word s s p
  | turn : First w a → Offer p a ks →
      Entry (some w) ⟨rs,some .end⟩ ⟨rs,some w⟩ p

abbrev Guarded (word : Option Sequence.Session) (I : Interface V) (P : Program V) :=
  CheckedFor I P fun i => ∀ v, (I.fn i).input v → ∃ u,
    Entry word (I.fn i).start u ((P.code i).sub (single v)) ∧
    Typed I [] (I.fn i).effects u ((P.code i).sub (single v)) (I.fn i).result (I.fn i).finish

theorem Checked.guarded (checked : Checked I P) : Guarded none I P :=
  ⟨fun i _ arg => ⟨_,.same,(checked.code i).beta arg⟩,
    checked.handler,checked.pureValue,checked.reply⟩

theorem Guarded.preservation (checked : Guarded word I P) (typed : Typed I [] d s p A t)
    (step : Step P p q) : ∃ u, Entry word s u q ∧ Typed I [] d u q A t := by
  induction step generalizing d s A t with
  | @call v f _ read =>
    cases typed with
    | call arg agree =>
      obtain ⟨accept,rfl,sub,rfl,rfl⟩ := agree v (arg.read read)
      obtain ⟨u,start,body⟩ := checked.code (f v) v accept
      exact ⟨u,start,body.weaken sub⟩
  | runPure read step =>
    cases typed with
    | runPure ty args =>
      obtain ⟨_,r,h⟩ := args.closed ty
      cases Option.some.inj (r.symm.trans read)
      exact ⟨_,.same,.eval (RecursiveFunctions.preservation step h)⟩
  | pureValue read value =>
    cases typed with
    | runPure ty args =>
      obtain ⟨_,r,h⟩ := args.closed ty
      cases Option.some.inj (r.symm.trans read)
      exact ⟨_,.same,.ret (.lit (checked.pureValue _ _ value h))⟩
  | branch read =>
    cases typed with | branch _ yes no => exact ⟨_,.same,by split <;> assumption⟩
  | bind _ ih =>
    cases typed with
    | bind m k =>
      obtain ⟨u,entry,body⟩ := ih m
      refine ⟨u,?_,.bind body k⟩
      cases entry with
      | same => exact .same
      | turn first seen => exact .turn first (.bind seen)
  | beta read =>
    cases typed with
    | bind m k =>
      cases m with | ret value => exact ⟨_,.same,k.beta (value.read read)⟩
  | handle _ ih =>
    cases typed with
    | handle m sub =>
      obtain ⟨u,entry,body⟩ := ih m
      refine ⟨u,?_,.handle body sub⟩
      cases entry with
      | same => exact .same
      | turn first seen => exact .turn first (.handle seen)
  | @finish _ h _ read =>
    cases typed with
    | handle m sub =>
      cases m with
      | ret value => exact ⟨_,.same,((checked.handler h).returns.beta (value.read read)).weaken sub⟩
  | capture occ found => exact ⟨_,.same,intercept checked typed occ found⟩

theorem preservation (checked : Checked I P) (typed : Typed I [] d s p A t)
    (step : Step P p q) : Typed I [] d s q A t := by
  obtain ⟨u,entry,body⟩ := checked.guarded.preservation typed step
  cases entry
  exact body

inductive Progress (P : Program V) : Term V → Prop where
  | done : a.read = some v → Progress P (.ret a)
  | step : Step P p q → Progress P p
  | request : Exposed P p o v ks → Progress P p
  | action : Offer p a ks → Progress P p

theorem progress (P : Program V) (typed : Typed I [] d s p A t) : Progress P p := by
  generalize eq : ([] : Context V) = Γ at typed
  induction typed with
  | ret h => subst_vars; exact .done h.closed.choose_spec.1
  | call h _ => subst_vars; exact .step (.call h.closed.choose_spec.1)
  | perform h _ => subst_vars; exact .request (.perform h.closed.choose_spec.1)
  | action => exact .action .action
  | runPure h args =>
    subst_vars
    obtain ⟨_,read,ty⟩ := args.closed h
    obtain value | ⟨_,step⟩ := RecursiveFunctions.progress ty
    · exact .step (.pureValue read value)
    · exact .step (.runPure read step)
  | branch h _ _ _ _ => subst_vars; exact .step (.branch h.closed.choose_spec.1)
  | bind _ _ ih _ =>
    cases ih eq with
    | done read => exact .step (.beta read)
    | step step => exact .step (.bind step)
    | request occ => exact .request (.bind occ)
    | action seen => exact .action (.bind seen)
  | @handle _ h _ _ _ _ _ ih =>
    cases ih eq with
    | done read => exact .step (.finish read)
    | step step => exact .step (.handle step)
    | action seen => exact .action (.handle seen)
    | @request _ o _ _ occ =>
      cases hit : (P.handler h).lookup o with
      | none => exact .request (.forward occ hit)
      | some pair => cases pair; exact .step (.capture occ hit)

/-- Pure reduction is allowed to diverge. Every finite prefix preserves
    the very same input and output, including the entire unused frame. -/
inductive Steps (P : Program V) : Term V → Term V → Prop where
  | nil : Steps P p p
  | cons : Step P p q → Steps P q t → Steps P p t

theorem soundness (checked : Checked I P) (typed : Typed I [] d s p A t)
    (steps : Steps P p q) : Typed I [] d s q A t ∧ Progress P q := by
  induction steps with
  | nil => exact ⟨typed,progress P typed⟩
  | cons step _ ih => exact ih (preservation checked typed step)

end Koto.Kernel
