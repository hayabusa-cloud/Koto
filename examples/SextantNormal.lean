import SextantProfile
import SextantSplit

namespace Koto.Sextant
open Sounding

variable {Q R : Type} {n : Nat}

def denote (p : Code Q R) (h : Fits n p) : Behavior Q R n := ⟨value p,p,h,rfl⟩

theorem expandCode (q : Q) (k : R → Code Q R) (h : ∀ r, Fits n (k r)) :
    Same (.ask q k) (issue q (fun r => denote (k r) (h r))) := by
  intro t
  rw [atRoot]
  rfl

noncomputable def normal : Bool ⊕ (Q × {a : Signal Q R n // Active a}) → Behavior Q R (n+1)
  | .inl b => constant b
  | .inr (q,a) => extendSignal q a.val

theorem exhaustive (x : Behavior Q R (n+1)) : ∃ y, normal y = x := by
  obtain ⟨_,p,h,rfl⟩ := x
  cases p with
  | give b => exact ⟨.inl b,rfl⟩
  | ask q k =>
    let a : Signal Q R n := fun r => denote (k r) (h r)
    by_cases e : Active a
    · exact ⟨.inr (q,⟨a,e⟩),Subtype.ext (funext fun t => (expandCode q k h t).symm)⟩
    let f := value (Code.ask q k)
    by_cases d : ∃ t, f t = true
    · obtain ⟨u,l⟩ := d
      refine ⟨.inl true,Subtype.ext (funext fun t => ?_)⟩
      change true = f t
      rw [← l]
      exact Classical.byContradiction fun ne => e ⟨u [] q,t [] q,rest u q,rest t q,ne⟩
    refine ⟨.inl false,Subtype.ext (funext fun t => ?_)⟩
    change false = f t
    cases e' : f t with
    | false => rfl
    | true => exact False.elim (d ⟨t,e'⟩)

theorem distinguish (b : Bool) (q : Q) (a : {s : Signal Q R n // Active s}) :
    normal (.inl b) ≠ normal (.inr (q,a)) := by
  intro eq
  have e (r : R) (t : Response Q R) : (a.val r).val t = b := by
    have v := congrFun (congrArg Subtype.val eq) (graft (fun _ => r) (fun _ => t))
    change b = value (issue q a.val) _ at v
    rw [atRoot] at v
    exact v.symm
  obtain ⟨r,s,t,u,k⟩ := a.property
  exact k ((e r t).trans (e s u).symm)

variable [Nonempty R]

theorem constantUnique {a b : Bool} (e : (constant a : Behavior Q R n) = constant b) :
    a = b := by
  obtain ⟨r⟩ := ‹Nonempty R›
  exact congrFun (congrArg Subtype.val e) (fun _ _ => r)

theorem canonical (x y : Bool ⊕ (Q × {a : Signal Q R n // Active a}))
    (e : normal x = normal y) : x = y := by
  rcases x with b|⟨p,a⟩ <;> rcases y with d|⟨q,c⟩
  · exact congrArg Sum.inl (constantUnique (Q:=Q) (R:=R) (n:=n+1) e)
  · exact False.elim (distinguish _ _ _ e)
  · exact False.elim (distinguish _ _ _ e.symm)
  have v : Same (issue p a.val) (issue q c.val) := fun t => congrFun (congrArg Subtype.val e) t
  exact congrArg Sum.inr (Prod.ext (forced v a.property) (Subtype.ext (diagonal v)))

theorem idleSize : Size {a : Signal Q R n // ¬ Active a} 2 := by
  obtain ⟨r⟩ := ‹Nonempty R›
  apply boolSize.via (fun b => ⟨fun _ => constant b,(idle _).mpr ⟨b,rfl⟩⟩)
  · intro x y k
    exact constantUnique (Q:=Q) (R:=R) (n:=n) (congrFun (congrArg Subtype.val k) r)
  intro a
  obtain ⟨b,e⟩ := (idle a.val).mp a.property
  exact ⟨b,Subtype.ext e.symm⟩

theorem zeroSize : Size (Behavior Q R 0) 2 := by
  apply boolSize.via constant
  · exact fun _ _ k => constantUnique k
  rintro ⟨_,p,h,rfl⟩
  cases p with
  | give b => exact ⟨b,rfl⟩
  | ask q k => exact False.elim h

end Koto.Sextant
