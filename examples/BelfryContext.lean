import BelfrySupport

namespace Koto.Belfry
open Cairn
variable {F X Y J : Type}
variable {p : Policy F} {g : Family F X}

def below (c : Clauses F) (l : List F) := ∃ r, c r ∧ ∀ a ∈ r, a ∈ l

theorem rejected (l : List F) :
    ¬ Clean (active g (decline l)) ↔ below (loss g) l := by
  classical
  rw [obstruction]
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    intro r d
    exact Classical.byContradiction (fun no => bad ⟨r,d,fun a u =>
      Classical.byContradiction fun v => no ⟨a,u,v⟩⟩)
  rintro ⟨r,d,u⟩ ok
  obtain ⟨a,v,w⟩ := ok _ d
  exact w (u a v)

theorem forced (s : J → X) (i j : J) (b : Bool) (l : List F) :
    included (active g (decline l)) s i j b ↔
    below (fun r => project g s r i j b) l := by
  classical
  constructor
  · intro h
    obtain ⟨r,d,u⟩ := collect h
    exact ⟨r,d,fun a v => Classical.byContradiction (u a v)⟩
  rintro ⟨r,d,u⟩
  exact expose d (fun a v n => n (u a v))

def Refines (g : Family F X) (s : J → X) (k : Family F Y) (t : J → Y) :=
  ∀ p a, admits g s p a → admits k t p a

/-- A failed replacement is visible at a resource policy formed by
omitting just one new witness list, even if F is infinite. -/
theorem basis (g : Family F X) (s : J → X) (k : Family F Y) (t : J → Y) :
    Refines g s k t ↔
    (∀ l, loss k l → below (loss g) l) ∧
    ∀ l i j b, project k t l i j b →
      below (loss g) l ∨ below (fun r => project g s r i j b) l := by
  classical
  constructor
  · intro h
    have pass l := (substitution (active g (decline l)) s
      (active k (decline l)) t).mp (h (decline l))
    constructor
    · intro l u
      exact (rejected l).mp (fun c =>
        (rejected l).mpr ⟨l,u,fun _ v => v⟩ (pass l c).1)
    intro l i j b v
    by_cases c : Clean (active g (decline l))
    · exact .inr ((forced s i j b l).mp ((pass l c).2 _ _ _
        ((forced t i j b l).mpr ⟨l,v,fun _ u => u⟩)))
    exact .inl ((rejected l).mp c)
  rintro ⟨bad,paths⟩ p a u
  obtain ⟨ok,h⟩ := (hide _ _).mp u
  have fail (l : List F) (d : below (loss g) l) : ∃ a ∈ l, p a := by
    obtain ⟨r,v,w⟩ := d
    obtain ⟨a,i,j⟩ := ok r v
    exact ⟨a,w a i,j⟩
  apply (hide _ _).mpr
  refine ⟨fun l v => fail l (bad l v),?_⟩
  rintro i j b ⟨l,m,n⟩
  rcases paths l i j b m with d|⟨r,d,v⟩
  · obtain ⟨a,e,z⟩ := fail l d
    exact (n a e z).elim
  exact h i j b ⟨r,d,fun a e => n a (v a e)⟩

/-- Synchronize two independent fragments on their exposed names.
No selection of a resource budget precedes this elimination. -/
theorem stitch (g : Family F X) (s : J → X) (k : Family F Y) (t : J → Y) :
    (∃ a, admits g s p a ∧ admits k t p a) ↔
      meets p (loss g) ∧ meets p (loss k) ∧
      meets p (loss (fun l i j b => project g s l i j b ∨ project k t l i j b)) := by
  constructor
  · rintro ⟨a,u,v⟩
    obtain ⟨h,x⟩ := (hide _ _).mp u
    obtain ⟨z,y⟩ := (hide _ _).mp v
    refine ⟨h,z,?_⟩
    apply obstruction.mp
    apply clean (f := a)
    rintro i j b ⟨l,d,n⟩
    exact d.elim (fun e => x i j b ⟨l,e,n⟩) (fun e => y i j b ⟨l,e,n⟩)
  rintro ⟨u,v,c⟩
  obtain ⟨a,w⟩ := sectionOf _ (obstruction.mpr c)
  refine ⟨a,(hide _ _).mpr ⟨u,?_⟩,(hide _ _).mpr ⟨v,?_⟩⟩
  · rintro i j b ⟨l,d,n⟩
    exact w i j b ⟨l,.inl d,n⟩
  · rintro i j b ⟨l,d,n⟩
    exact w i j b ⟨l,.inr d,n⟩

end Koto.Belfry
