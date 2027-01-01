import FacetChange

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I J H X : Type} {F : I → Bag T} {D : J → Bag T} {B : H → Bag T}
  {x y z : Bag T}

/-- An evaluator has to predict the new verdict under every future
arrival. For reduced demands this forces recovery of every new bit. -/
def Predicts (tag : Bag T → X) (D : J → Bag T) (x : Bag T) :=
  ∃ f : X → Bag T → Prop, ∀ y z, f (tag y) z ↔ wins D (add (add x y) z)

theorem mustKnow {tag : Bag T → X} (d : Reduced D) :
    Predicts tag D x ↔ ∃ f : X → Bag J, ∀ y, f (tag y) = status D (add x y) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun s j => f s (fun t => ¬ D j t),?_⟩
    intro u
    funext j
    exact propext ((h _ _).trans (testClause d j))
  rintro ⟨f,h⟩
  refine ⟨fun s z => ∀ j, add (f s) (status D z) j,fun u z => ?_⟩
  change (∀ j, add (f (tag u)) (status D z) j) ↔ _
  rw [h,← report]
  exact Iff.rfl

def oldTag (F : I → Bag T) (r : Bag T) (y : Bag T) := (status F y,save r y)

theorem rawBound {r : Bag T} (d : Reduced D) :
    Predicts (oldTag F r) D x ↔ part (gap F D x) r := by
  rw [mustKnow d,← leastRepair]
  exact ⟨fun ⟨f,h⟩ => ⟨fun a b => f (a,b),h⟩,fun ⟨f,h⟩ => ⟨fun p => f p.1 p.2,h⟩⟩

/-- One freely chosen extra bit per h. The sender need only respect
binary union, with no assumptions about how its bits were computed. -/
def Width (F : I → Bag T) (D : J → Bag T) (x : Bag T) (H : Type) :=
  ∃ extra : Bag T → Bag H,
    (∀ y z, extra (add y z) = add (extra y) (extra z)) ∧
    Predicts (fun y => (status F y,extra y)) D x

/-- Rectangles may extend over already served pairs inside D.
Only missing pairs of unresolved objectives require coverage. -/
def CoverBy (F : I → Bag T) (D : J → Bag T) (x : Bag T) (B : H → Bag T) :=
  ∀ j, ¬ hit (D j) x → ∀ t, D j t → ¬ inside F (D j) t → inside B (D j) t

def both (F : I → Bag T) (B : H → Bag T) : I ⊕ H → Bag T := Sum.elim F B

def zipBits (a : Bag I) (b : Bag H) : Bag (I ⊕ H) := Sum.elim a b

theorem packetPair (F : I → Bag T) (B : H → Bag T) (y : Bag T) :
    zipBits (status F y) (status B y) = status (both F B) y := by
  funext k
  cases k <;> rfl

theorem translates (c : CoverBy F D x B) :
    ∃ f : Bag (I ⊕ H) → Bag J, ∀ y, f (status (both F B) y) = status D (add x y) := by
  apply coarsening.mpr
  intro j n t a
  by_cases e : inside F (D j) t
  · obtain ⟨i,p,q⟩ := e
    exact ⟨.inl i,p,q⟩
  obtain ⟨i,p,q⟩ := c j n t a e
  exact ⟨.inr i,p,q⟩

theorem singletonTest {extra : Bag T → Bag H}
    (join : ∀ y z, extra (add y z) = add (extra y) (extra z))
    (p : part y z) : part (extra y) (extra z) := by
  have e : add y z = z :=
    funext fun _ => propext ⟨fun h => Or.elim h (p _) id,Or.inr⟩
  intro i h
  have w : add (extra y) (extra z) i := .inl h
  rw [← join,e] at w
  exact w

theorem widthLower (d : Reduced D) (w : Width F D x H) :
    ∃ B : H → Bag T, CoverBy F D x B := by
  obtain ⟨extra,join,pred⟩ := w
  obtain ⟨f,h⟩ := (mustKnow d).mp pred
  refine ⟨fun i u => extra (one u) i,?_⟩
  intro j n t a p
  let z := fun u => ¬ D j u
  have diff : extra z ≠ extra (add z (one t)) := by
    intro eq
    have e : status D (add x z) = status D (add x (add z (one t))) := by
      rw [← h,← h,eq,show status F z = _ from hide p]
    have yes : status D (add x (add z (one t))) j := ⟨t,a,.inr (.inr rfl)⟩
    rw [← e] at yes
    rcases hitAdd.mp yes with u|⟨_,v,k⟩
    · exact n u
    · exact k v
  apply Classical.byContradiction
  intro no
  apply diff
  rw [join]
  funext i
  apply propext
  refine ⟨Or.inl,?_⟩
  rintro (u|u)
  · exact u
  apply Classical.byContradiction
  intro e
  refine no ⟨i,u,?_⟩
  intro v hv
  apply Classical.byContradiction
  intro outside
  exact e (singletonTest (y:=one v) (z:=z) join
    (fun a eq => (show a = v from eq).symm ▸ outside) i hv)

theorem exactWidth (d : Reduced D) :
    Width F D x H ↔ ∃ B : H → Bag T, CoverBy F D x B := by
  refine ⟨widthLower d,?_⟩
  rintro ⟨B,c⟩
  obtain ⟨f,h⟩ := translates c
  refine ⟨status B,fun _ _ => report,(mustKnow d).mpr ⟨fun p => f (zipBits p.1 p.2),?_⟩⟩
  intro y
  simpa only [packetPair] using h y

end Koto.Facet
