import FacetWait

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

/-- One bit per obstruction. It records whether this obstruction
has been ruled out by any report seen so far. -/
def status {T I : Type} (F : I → Bag T) (x : Bag T) : Bag I :=
  fun i => hit (F i) x

variable {T I J H X : Type} {F : I → Bag T} {D : J → Bag T} {B : H → Bag T}
  {x y z : Bag T}

theorem report : status F (add x y) = add (status F x) (status F y) :=
  funext fun _ => propext hitAdd

theorem addAssoc : add (add x y) z = add x (add y z) :=
  funext fun _ => propext or_assoc

theorem addComm : add x y = add y x := funext fun _ => propext or_comm
theorem addSelf : add x x = x := funext fun _ => or_self _

/-- Quotient away duplicate or redundant clauses before comparing
their reports. A clause is redundant when it strictly contains another. -/
def Reduced (F : I → Bag T) := ∀ i j, part (F i) (F j) → part (F j) (F i)

def Residual (F : I → Bag T) (x : Bag T) : Bag (Bag T) :=
  fun y => wins F (add x y)

theorem testClause (a : Reduced F) (i : I) :
    wins F (add x (fun t => ¬ F i t)) ↔ status F x i := by
  constructor
  · intro h
    rcases hitAdd.mp (h i) with k|⟨_,j,k⟩
    · exact k
    · exact (k j).elim
  intro h j
  apply hitAdd.mpr
  by_cases p : part (F j) (F i)
  · obtain ⟨t,v,w⟩ := h
    exact Or.inl ⟨t,a j i p t v,w⟩
  right
  apply Classical.byContradiction
  exact fun no => p (fun t v => Classical.byContradiction (fun e => no ⟨t,v,e⟩))

theorem exactMemory (a : Reduced F) :
    Residual F x = Residual F y ↔ status F x = status F y := by
  constructor
  · intro h
    funext i
    apply propext
    rw [← testClause a,← testClause a]
    exact iff_of_eq (congrFun h _)
  intro h
  funext z
  change (∀ i, status F (add x z) i) = (∀ i, status F (add y z) i)
  rw [report,report,h]

/-- A competitor can use private state of any type. Correctness
requires all further joint extensions to remain observable. -/
structure Summary (F : I → Bag T) (X : Type) where
  send : Bag T → X
  merge : X → X → X
  ready : X → Prop
  combine : ∀ x y, merge (send x) (send y) = send (add x y)
  correct : ∀ x, ready (send x) ↔ wins F x

def monitor (F : I → Bag T) : Summary F (Bag I) where
  send := status F
  merge := add
  ready r := ∀ i, r i
  combine _ _ := report.symm
  correct _ := Iff.rfl

theorem Summary.lower (c : Summary F X) (a : Reduced F)
    (eq : c.send x = c.send y) : status F x = status F y := by
  apply (exactMemory a).mp
  funext z
  change wins F (add x z) = wins F (add y z)
  apply propext
  rw [← c.correct,← c.correct,← c.combine,← c.combine,eq]

/-- A private contributor for each objective suffices to attain
every bit pattern. Such patterns cannot share a symbol. -/
def Private (F : I → Bag T) (t : I → T) :=
  ∀ i j, F i (t j) ↔ i = j

def select (t : I → T) (r : Bag I) : Bag T := fun u => ∃ i, r i ∧ t i = u

theorem privateReduced {t : I → T} (p : Private F t) : Reduced F := by
  intro i j h
  have e := (p j i).mp (h _ ((p i i).mpr rfl))
  subst j
  exact fun _ k => k

theorem allPatterns {t : I → T} (p : Private F t) (r : Bag I) :
    status F (select t r) = r := by
  funext i
  apply propext
  constructor
  · rintro ⟨_,v,j,k,rfl⟩
    exact (p i j).mp v ▸ k
  intro h
  exact ⟨_,(p i i).mpr rfl,i,h,rfl⟩

theorem cube (c : Summary F X) {t : I → T} (p : Private F t) :
    ∃ f : Bag I → X, ∀ u v, f u = f v → u = v := by
  refine ⟨fun u => c.send (select t u),?_⟩
  intro u v e
  have h := c.lower (privateReduced p) e
  rwa [allPatterns p,allPatterns p] at h

end Koto.Facet
