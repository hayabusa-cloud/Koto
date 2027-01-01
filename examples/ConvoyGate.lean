import MovingNeeds

/-! Each first displacement advances a port to the next generation.
Point clients may see all unread old words. The last displacement
publishes the entire cohort, leaving only the closing hole. -/
namespace Koto.ConvoyGate
open MovingNeeds
variable {A : Type}

/-- Observations before and after an atomic all-false to all-true
operation are nondecreasing. This separates policies even if the
application usually returns very little information. -/
def Serial (history : List Bool) :=
  ∃ l r : List Bool, history = l ++ r ∧ true ∉ l ∧ false ∉ r

theorem inversion (l mid r : List Bool) :
    ¬ Serial (l ++ true :: (mid ++ false :: r)) := by
  rintro ⟨u,v,e,left,right⟩
  have h : ∀ x y : List Bool, x ++ true::y = u ++ v → false ∉ y := by
    clear e
    intro x
    induction x generalizing u with
    | nil =>
      intro y eq
      cases u with
      | nil =>
        simp only [List.nil_append] at eq
        subst v
        exact fun m => right (.tail _ m)
      | cons a u =>
        have p : true = a := (List.cons.inj eq).1
        exact False.elim (left (by simp [p]))
    | cons x xs ih =>
      intro y eq
      cases u with
      | nil =>
        rw [List.nil_append] at eq
        subst v
        exact fun m => right (by simp [m])
      | cons a u =>
        exact ih u (fun m => left (.tail _ m)) y (List.cons.inj eq).2
  exact h l _ e (by simp)

def Admissible (post old : A → Prop) :=
  ∀ x y, post x → old y → Serial [true,false]

theorem freeze (post old : A → Prop) (openOld : ∃ y, old y) :
    Admissible post old ↔ ∀ x, ¬ post x := by
  obtain ⟨y,o⟩ := openOld
  exact ⟨fun h x p => inversion [] [] [] (h x y p o),fun n x _ p => False.elim (n x p)⟩

/-- Global readiness on a legal trajectory. Observations at other
ports can vary arbitrarily. The step on which readiness changes
differs only at the physical witness. -/
structure Publication (S A V : Type) where
  read : S → A → V
  ready : S → Prop
  pivot : A
  test : V → Prop
  correct : ∀ s, test (read s pivot) ↔ ready s
  edge : ∃ s t, ¬ ready s ∧ ready t ∧ Agree (· ≠ pivot) (read s) (read t)

variable {S V : Type} (pub : Publication S A V)

def Decides (p : Grant A) :=
  ∀ s t, Agree p (pub.read s) (pub.read t) → (pub.ready s ↔ pub.ready t)

theorem minimum (p : Grant A) : Decides pub p ↔ p pub.pivot := by
  constructor
  · intro h
    obtain ⟨s,t,before,after,off⟩ := pub.edge
    apply Classical.byContradiction
    intro miss
    exact before ((h s t (fun i m => off i (fun e => miss (e ▸ m)))).mpr after)
  intro pivot s t eq
  rw [← pub.correct,← pub.correct,eq _ pivot]

/-- Fixed logical phases from a list of distinct destination writes.
A nonempty proper prefix has not reached the publication word. -/
def flags [DecidableEq A] (xs : List A) : A → Bool := fun i => decide (i ∈ xs)

def wheel [DecidableEq A] (p : List A) (z : A) (fresh : z ∉ p) :
    Publication {xs : List A // xs.IsPrefix (p ++ [z])} A Bool where
  read := fun xs => flags xs.val
  ready := fun xs => xs.val = p ++ [z]
  pivot := z
  test := (· = true)
  correct := by
    rintro ⟨xs,h⟩
    simp only [flags,decide_eq_true_eq]
    constructor
    · intro mem
      by_cases small : xs.length ≤ p.length
      · exact False.elim (fresh ((List.prefix_of_prefix_length_le h
          (show p.IsPrefix (p ++ [z]) from ⟨[z],rfl⟩) small).subset mem))
      have ub := h.length_le
      apply h.eq_of_length
      simp only [List.length_append,List.length_cons,List.length_nil] at ub ⊢
      omega
    rintro rfl
    simp
  edge := by
    refine ⟨⟨p,⟨[z],rfl⟩⟩,⟨p ++ [z],List.prefix_refl _⟩,by simp,rfl,?_⟩
    intro a ne
    simp [flags,ne]

theorem delayed {seen pubAt now pubNow : Nat}
    (permitted : seen ≤ pubAt) (grows : pubAt ≤ pubNow)
    (cas : seen = now) : now ≤ pubNow := by omega

/-- An old offer may be retained until any later unpublished
incarnation of the same field at the same port. A successful stale
comparison would spend an old admission on the new result. -/
def Safe (tag : Nat → V) (survives : Nat → Nat → Prop) :=
  ∀ i j, survives i j → i < j → tag i ≠ tag j

def Sound (tag : Nat → V) (survives : Nat → Nat → Prop) :=
  ∀ i j cut, survives i j → i ≤ cut → tag i = tag j → j ≤ cut

theorem generations (tag : Nat → V) (survives : Nat → Nat → Prop) :
    Sound tag survives ↔ Safe tag survives := by
  constructor
  · intro h i j live lt eq
    exact (Nat.not_le_of_lt lt) (h i j i live (Nat.le_refl _) eq)
  intro h i j cut live old eq
  exact Nat.le_trans (Nat.le_of_not_gt fun lt => h i j live lt eq) old

theorem joint (tag : Nat → V) (left right : Nat → Nat → Prop) :
    Sound tag (fun i j => left i j ∨ right i j) ↔
      Sound tag left ∧ Sound tag right := by
  exact ⟨fun h => ⟨fun i j c e => h i j c (.inl e),fun i j c e => h i j c (.inr e)⟩,
    fun ⟨l,r⟩ i j c e => e.elim (l i j c) (r i j c)⟩

end Koto.ConvoyGate
