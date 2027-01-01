import SoundingGame

namespace Koto.Sextant
open Sounding

/-! A responder can remember the entire question history. Repeating
a question imposes no equality between replies at different times. -/

abbrev Response (Q R : Type) := List Q → Q → R

variable {X Q R : Type}

def rest (t : Response Q R) (q : Q) : Response Q R := fun w => t (q::w)

def graft (a : Q → R) (k : Q → Response Q R) : Response Q R
  | [] => a
  | q :: w => k q w

def value : Code Q R → Response Q R → Bool
  | .give b, _ => b
  | .ask q k, t => value (k (t [] q)) (rest t q)

/-- A deterministic resolution of all branches from a live state.
Evidence can be a relation. The same hidden state may admit many resolutions. -/
def Admits (g : Game X Q R) (x : X) (t : Response Q R) :=
  ∃ P : X → Response Q R → Prop, P x t ∧
    ∀ y u, P y u → ∀ q, ∃ z, g.step y q (u [] q) z ∧ P z (rest u q)

variable {g : Game X Q R} {x y : X} {q : Q} {r : R} {t : Response Q R}

theorem unfoldResponse (h : Admits g x t) (q : Q) :
    ∃ y, g.step x q (t [] q) y ∧ Admits g y (rest t q) := by
  obtain ⟨P,p,k⟩ := h
  obtain ⟨y,s,d⟩ := k x t p q
  exact ⟨y,s,P,d,k⟩

theorem assemble (h : ∀ q, ∃ y, g.step x q (t [] q) y ∧ Admits g y (rest t q)) :
    Admits g x t := by
  refine ⟨fun y u => (x = y ∧ t = u) ∨ Admits g y u,.inl ⟨rfl,rfl⟩,?_⟩
  intro y u p a
  have e : ∃ z, g.step y a (u [] a) z ∧ Admits g z (rest u a) := by
    rcases p with ⟨rfl,rfl⟩|k
    · exact h a
    exact unfoldResponse k a
  obtain ⟨z,s,k⟩ := e
  exact ⟨z,s,.inr k⟩

def follow (f : X → Q → R × X) (x : X) : Response Q R
  | [] => fun a => (f x a).1
  | a :: w => follow f (f x a).2 w

theorem habitat (g : Game X Q R) (x : X) : ∃ t, Admits g x t := by
  have total (y : X) (a : Q) : ∃ z : R × X, g.step y a z.1 z.2 := by
    obtain ⟨b,w,h⟩ := g.total y a
    exact ⟨(b,w),h⟩
  let f := fun y a => Classical.choose (total y a)
  refine ⟨follow f x,fun y u => u = follow f y,rfl,?_⟩
  rintro y _ rfl a
  exact ⟨(f y a).2,Classical.choose_spec (total y a),rfl⟩

/-- A specified reply and continuation can always be extended to a
whole responder, filling unrelated branches with legal choices. -/
theorem extend (s : g.step x q r y) (h : Admits g y t) :
    ∃ u, Admits g x u ∧ u [] q = r ∧ rest u q = t := by
  classical
  have can (a : Q) : ∃ v : R × Response Q R, ∃ z, g.step x a v.1 z ∧ Admits g z v.2 := by
    obtain ⟨b,z,k⟩ := g.total x a
    obtain ⟨u,l⟩ := habitat g z
    exact ⟨(b,u),z,k,l⟩
  let f := fun a => if a = q then (r,t) else Classical.choose (can a)
  refine ⟨graft (fun a => (f a).1) (fun a => (f a).2),assemble ?_,?_,?_⟩
  · intro a
    change ∃ z, g.step x a (f a).1 z ∧ Admits g z (f a).2
    by_cases e : a = q
    · subst a
      simpa [f] using (show ∃ z, g.step x q r z ∧ Admits g z t from ⟨y,s,h⟩)
    simpa [f,e] using Classical.choose_spec (can a)
  · change (f q).1 = r
    simp [f]
  change (f q).2 = t
  simp [f]

theorem resolution (p : Code Q R) :
    Safe g p x ↔ ∀ t, Admits g x t → value p t = g.due x := by
  induction p generalizing x with
  | give b =>
    obtain ⟨u,l⟩ := habitat g x
    exact ⟨fun e _ _ => Eq.symm e,fun h => (h u l).symm⟩
  | ask a k ih =>
    constructor
    · intro ok u h
      obtain ⟨z,s,e⟩ := unfoldResponse h a
      exact ((ih _).mp (ok _ z s) _ e).trans (g.keep s)
    intro h b z s
    apply (ih b).mpr
    intro v l
    obtain ⟨u,e,r,w⟩ := extend s l
    have eq := h u e
    rw [value,r,w,← g.keep s] at eq
    exact eq

end Koto.Sextant
