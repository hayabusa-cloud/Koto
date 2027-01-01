import MosaicProject

/-! Exactly which receipts admit a single least advancing explanation?
The quantifier ranges over arbitrary prior positive facts. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

variable {g : Test E}

def names : Test E → List E
  | .ret _ => []
  | .probe i l r => i :: (names l ++ names r)

theorem relevant (e : ∀ i, i ∈ names g → (u i ↔ v i)) : Accept u g ↔ Accept v g := by
  induction g with
  | ret => rfl
  | probe i l r a b =>
    have q := e i List.mem_cons_self
    have o := a fun j m => e j (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    have t := b fun j m => e j (List.mem_cons_of_mem _ (List.mem_append_right _ m))
    rw [Accept,Accept,q,o,t]

def Meets (p : Order E) (f : World E → Prop) :=
  ∀ u v, p.Cut u → p.Cut v → f u → f v → f (meet u v)

def Horn (p : Order E) (g : Test E) := Meets p (fun w => Accept w g)

theorem singleMeet (a : s.length ≤ 1) : Meets p (Allows s) := by
  rintro u v _ _ ⟨x,m,h⟩ ⟨y,n,k⟩
  have e : x = y := by
    cases s with
    | nil => cases m
    | cons z s =>
      cases s with
      | nil => exact (List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm
      | cons => simp at a
  subst y
  exact ⟨x,m,fun i b => ⟨h i b,k i b⟩⟩

theorem Thin.one (a : Thin p s) (h : Meets p (Allows s)) :
    s.length ≤ 1 := by
  cases s with
  | nil => simp
  | cons x s =>
    cases s with
    | nil => simp
    | cons y t =>
      have mx : x ∈ x::y::t := List.mem_cons_self
      have my : y ∈ x::y::t := List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨z,n,k⟩ := h _ _ (closed p x) (closed p y)
        ⟨x,mx,generates p x⟩ ⟨y,my,generates p y⟩
      have eq := a.unique n mx (fun i m => (k i m).1)
      subst z
      exact False.elim (((List.pairwise_cons.mp a).1 y List.mem_cons_self).1
        (fun i m => (k i m).2))

variable [DecidableRel p.rel]

theorem hornStep (h : Horn p g) (a : s.length ≤ 1) :
    (step p s g).length ≤ 1 := by
  apply Thin.one (irredundant p _)
  intro u v c d h₀ h₁
  obtain ⟨x,b,t,f,k⟩ := (step_iff c).mp h₀
  obtain ⟨y,e,r,l,m⟩ := (step_iff d).mp h₁
  exact (step_iff (c.meet d)).mpr ⟨_,b.meet e,singleMeet a _ _ b e t r,h _ _ b e f l,
    fun i z => ⟨k i z.1,m i z.2⟩⟩

theorem oneCut :
    Horn p g ↔ ∀ x : Support E, (step p [x] g).length ≤ 1 := by
  refine ⟨fun h _ => hornStep h (by simp),?_⟩
  intro h u v a b f k
  classical
  let xs := (names g).filter (fun i => decide (meet u v i))
  have seen : Holds xs (meet u v) := fun i m =>
    of_decide_eq_true (List.mem_filter.mp m).2
  have l : Allows (step p [xs] g) u :=
    (step_iff a).mpr ⟨u,a,⟨xs,List.mem_singleton_self _,fun i m => (seen i m).1⟩,f,fun _ z => z⟩
  have r : Allows (step p [xs] g) v :=
    (step_iff b).mpr ⟨v,b,⟨xs,List.mem_singleton_self _,fun i m => (seen i m).2⟩,k,fun _ z => z⟩
  obtain ⟨w,c,⟨y,m,t⟩,ok,e⟩ :=
    (step_iff (a.meet b)).mp (singleMeet (h xs) u v a b l r)
  have eq := List.mem_singleton.mp m
  subst y
  apply (relevant (u:=w) (v:=meet u v) (g:=g) ?_).mp ok
  exact fun i z => ⟨e i,fun q => t i (List.mem_filter.mpr ⟨z,decide_eq_true q⟩)⟩

theorem oneHistory {gs : List (Test E)} (k : ∀ g, g ∈ gs → Horn p g) (a : s.length ≤ 1) :
    (run p s gs).length ≤ 1 := by
  induction gs generalizing s with
  | nil => exact a
  | cons g gs ih =>
    exact ih (s:=step p s g) (fun _ m => k _ (List.mem_cons_of_mem _ m))
      (hornStep (k _ List.mem_cons_self) a)

theorem unavoidable (bad : ¬ Horn p g) :
    ∃ x : Support E, ∀ t : Basis E, t.length ≤ 1 →
      ¬ SameTests p (fun _ => True) (step p [x] g) t := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply oneCut.mpr
  intro x
  apply Classical.byContradiction
  intro large
  apply no
  refine ⟨x,fun t a h => large ?_⟩
  exact Nat.le_trans ((irredundant p _).least (allEvents.mp (same_iff.mpr h))) a

end Koto.Mosaic
