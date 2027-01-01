import PrismOrder

/-! A placement gives a preorder between observation occurrences.
Related occurrences may be simultaneous. Worlds can grow between them. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

variable {A : Type} {s : Order A} {ask : A → E} {stream : A → World E}

def Grows (s : Order A) (stream : A → World E) :=
  ∀ a b, s.rel a b → stream a ⊑ₚ stream b

def FromReads (p : Order E) (ask : A → E) (answer : A → Prop) : World E :=
  fun i => ∃ a, answer a ∧ p.rel i (ask a)

theorem past (p : Order E) (ask : A → E) (answer : A → Prop) :
    p.Cut (FromReads p ask answer) := by
  rintro i j h ⟨a,t,k⟩
  exact ⟨a,t,p.trans h k⟩

def Realizes (ask : A → E) (answer : A → Prop) (w : World E) :=
  ∀ a, w (ask a) ↔ answer a

def Ordered (p : Order E) (ask : A → E) (answer : A → Prop) :=
  ∀ a b, p.rel (ask a) (ask b) → answer b → answer a

theorem feasible {answer : A → Prop} :
    (∃ w, p.Cut w ∧ Realizes ask answer w) ↔ Ordered p ask answer := by
  constructor
  · rintro ⟨w,c,h⟩ a b r m
    exact (h a).mp (c r ((h b).mpr m))
  · intro h
    refine ⟨_,past p ask answer,?_⟩
    intro a
    exact ⟨fun ⟨b,m,r⟩ => h a b r m,fun m => ⟨a,m,p.refl _⟩⟩

def Reverse (p : Order E) (s : Order A) (ask : A → E) :=
  ∀ a b, p.rel (ask a) (ask b) → s.rel b a

def Answers (ask : A → E) (stream : A → World E) := fun a => stream a (ask a)

def Coherent (p : Order E) (s : Order A) (ask : A → E) :=
  ∀ stream, (∀ a, p.Cut (stream a)) → Grows s stream →
    ∃ w, p.Cut w ∧ Realizes ask (Answers ask stream) w

theorem batch : Coherent p s ask ↔ Reverse p s ask := by
  constructor
  · intro h a b r
    let moving (t : A) : World E := fun _ => s.rel b t
    have grows : Grows s moving := fun _ _ t _ e => s.trans e t
    have valid : ∀ t, p.Cut (moving t) := fun _ _ _ _ e => e
    exact feasible.mp (h moving valid grows) a b r (s.refl _)
  · intro h run ok monotone
    exact feasible.mpr fun a b r yes =>
      ok a r (monotone b a (h a b r) _ yes)

def demandOrder (p : Order E) (ask : A → E) : Order A where
  rel a b := p.rel (ask b) (ask a)
  refl _ := p.refl _
  trans h k := p.trans k h

theorem minimal (p : Order E) (ask : A → E) :
    Coherent p (demandOrder p ask) ask ∧
    ∀ s, Coherent p s ask → ∀ a b, (demandOrder p ask).rel a b → s.rel a b :=
  ⟨batch.mpr (fun _ _ e => e),fun _ h a b e => batch.mp h b a e⟩

theorem bounded (order : Reverse p s ask)
    (ok : ∀ t, p.Cut (stream t)) (grows : Grows s stream)
    (start : p.Cut u) (finish : p.Cut v) (span : u ⊑ₚ v)
    (lower : ∀ t, u ⊑ₚ stream t) (upper : ∀ t, stream t ⊑ₚ v) :
    let z := join u (FromReads p ask (Answers ask stream))
    p.Cut z ∧ u ⊑ₚ z ∧ z ⊑ₚ v ∧ Realizes ask (Answers ask stream) z ∧
    ∀ w, p.Cut w → u ⊑ₚ w → Realizes ask (Answers ask stream) w → z ⊑ₚ w := by
  have h := feasible.mp (batch.mpr order stream ok grows)
  refine ⟨start.join (past ..),fun _ e => .inl e,?_,?_,?_⟩
  · rintro i (e | ⟨a,t,k⟩)
    · exact span i e
    · exact finish k (upper a _ t)
  · intro a
    refine ⟨?_,fun m => .inr ⟨a,m,p.refl _⟩⟩
    rintro (e | ⟨b,m,k⟩)
    · exact lower a _ e
    · exact h a b k m
  · rintro w c g t i (e | ⟨a,m,k⟩)
    · exact g i e
    · exact c k ((t a).mpr m)

/-- The compiler may place different sites on different clocks. A placement
is safe exactly when the dependency order is preserved by the assignment. -/
theorem placement {Site : Type} (clock : Order Site) (home : A → Site) :
    Coherent p (demandOrder clock home) ask ↔
    ∀ a b, p.rel (ask a) (ask b) → clock.rel (home a) (home b) := batch

/-- A rank selects the issue order. A pair separated by a strict
dependency never needs to be polled for validation afterwards. -/
def ranked (rank : E → Nat) (ask : A → E) : Order A where
  rel a b := rank (ask b) ≤ rank (ask a)
  refl _ := Nat.le_refl _
  trans h k := Nat.le_trans k h

theorem rankedBatch (rank : E → Nat) (mono : ∀ i j, p.rel i j → rank i ≤ rank j)
    (ask : A → E) : Coherent p (ranked rank ask) ask :=
  batch.mpr fun _ _ e => mono _ _ e

end Koto.Prism
