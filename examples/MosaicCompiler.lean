import MosaicMinimum

/-! A public receipt is a Boolean test on a hidden source cut.
Internal decisions never enter the public history. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

abbrev Test (E : Type) := Script E Bool

def Accept (w : World E) : Test E → Prop
  | .ret b => b = true
  | .probe i l r => (w i ∧ Accept w l) ∨ (¬ w i ∧ Accept w r)

def Denies (y : Support E) (w : World E) := ∀ i, i ∈ y → ¬ w i

def Post (p : Order E) (before : World E → Prop) (g : Test E) (v : World E) :=
  ∃ w, p.Cut w ∧ before w ∧ Accept w g ∧ w ⊑ₚ v

variable {g l r : Test E}

theorem meaning [DecidablePred w] : Accept w g ↔ eval w g = true := by
  induction g with
  | ret => rfl
  | probe i l r a b =>
    by_cases e : w i <;> simp [Accept,eval,e,a,b]

def both (l r : Test E) := l.bind fun b => if b then r else .ret false

theorem atomic : Accept w (both l r) ↔ Accept w l ∧ Accept w r := by
  classical
  rw [meaning,meaning,meaning,both,sequencing]
  cases eval w l <;> simp [eval]

theorem positive : Holds (i::x) w ↔ w i ∧ Holds x w := by
  simp [Holds,or_imp,forall_and]

theorem negative : Denies (i::x) w ↔ ¬w i ∧ Denies x w := by
  simp [Denies,or_imp,forall_and]

theorem alternatives : Allows (s++t) v ↔ Allows s v ∨ Allows t v := by
  simp only [Allows,List.mem_append,or_and_right,exists_or]

variable [DecidableRel p.rel]

def paths (p : Order E) [DecidableRel p.rel] :
    Support E → Support E → Test E → Basis E
  | x,y,.ret b => if b && !(y.any (contains p x)) then [x] else []
  | x,y,.probe i l r => paths p (i::x) y l ++ paths p x (i::y) r

theorem leaf {b : Bool} :
    Allows (paths p x y (.ret b)) v ↔ b = true ∧ Denies y (cone p x) ∧ Holds x v := by
  have k : ¬ (y.any (contains p x)) = true ↔ Denies y (cone p x) := by
    simp [List.any_eq_true,contains_iff,Denies]
  rw [paths]
  split
  next h =>
    have e : b = true ∧ Denies y (cone p x) := by
      rw [← k]
      cases a : y.any (contains p x) <;> simp [a] at h ⊢
      exact h
    simp [Allows,e]
  next h =>
    have a : ¬ (b = true ∧ Denies y (cone p x)) := by
      rw [← k]
      cases c : y.any (contains p x) <;> simp [c] at h ⊢
      exact h
    simp [Allows,← and_assoc,a]

theorem enumerate (c : p.Cut v) :
    Allows (paths p x y g) v ↔
      ∃ w, p.Cut w ∧ Holds x w ∧ Denies y w ∧ Accept w g ∧ w ⊑ₚ v := by
  induction g generalizing x y with
  | ret b =>
    rw [leaf]
    constructor
    · rintro ⟨e,h,f⟩
      exact ⟨_,closed p x,generates p x,h,e,f.least c⟩
    rintro ⟨w,k,a,d,b,f⟩
    exact ⟨b,fun i h q => d i h (a.least k i q),a.more f⟩
  | probe i l r a b =>
    rw [paths,alternatives,a,b]
    constructor
    · rintro (⟨w,k,e,f,m,h⟩|⟨w,k,e,f,m,h⟩)
      · exact ⟨w,k,(positive.mp e).2,f,.inl ⟨(positive.mp e).1,m⟩,h⟩
      exact ⟨w,k,e,(negative.mp f).2,.inr ⟨(negative.mp f).1,m⟩,h⟩
    rintro ⟨w,k,e,f,m,h⟩
    rcases m with ⟨d,q⟩|⟨d,q⟩
    · exact .inl ⟨w,k,positive.mpr ⟨d,e⟩,f,q,h⟩
    exact .inr ⟨w,k,e,negative.mpr ⟨d,f⟩,q,h⟩

def step (p : Order E) [DecidableRel p.rel] (s : Basis E) (g : Test E) : Basis E :=
  reduce p (s.flatMap fun x => paths p x [] g)

theorem step_iff (c : p.Cut v) :
    Allows (step p s g) v ↔ Post p (Allows s) g v := by
  rw [step,reduce_iff c]
  constructor
  · rintro ⟨y,m,d⟩
    obtain ⟨x,h,k⟩ := List.mem_flatMap.mp m
    obtain ⟨w,e,a,_,r,t⟩ := (enumerate c).mp ⟨y,k,d⟩
    exact ⟨w,e,⟨x,h,a⟩,r,t⟩
  rintro ⟨w,e,⟨x,h,a⟩,r,t⟩
  obtain ⟨y,k,d⟩ := (enumerate (x:=x) (y:=[]) (g:=g) c).mpr
    ⟨w,e,a,by simp [Denies],r,t⟩
  exact ⟨y,List.mem_flatMap.mpr ⟨x,h,k⟩,d⟩

end Koto.Mosaic
