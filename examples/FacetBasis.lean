import FacetPlan

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I J H U : Type} {F : I → Bag T} {D : J → Bag T}
  {x : Bag T} {B : H → Bag T}

def family (D : J → Bag T) (sel : H → Bag J) : H → Bag T :=
  fun h t => ∀ j, sel h j → D j t

/-- A bit can always expand to the intersection of every destination
group that can use it. This also works for infinite token alphabets. -/
theorem close (c : CoverBy F D x B) :
    CoverBy F D x (family D (fun h j => part (B h) (D j))) := by
  intro j n t a p
  obtain ⟨h,v,w⟩ := c j n t a p
  exact ⟨h,fun _ i => i _ v,fun _ k => k j w⟩

theorem separated (r : Reduced D) (w : Width F D x H)
    (row : U → J) (key : U → T)
    (holes : ∀ u, ¬ hit (D (row u)) x ∧ D (row u) (key u) ∧ ¬ inside F (D (row u)) (key u))
    (apart : ∀ u v, D (row u) (key v) → D (row v) (key u) → u = v) :
    ∃ f : U → H, ∀ u v, f u = f v → u = v := by
  obtain ⟨C,c⟩ := widthLower r w
  have owned (u : U) := c _ (holes u).1 _ (holes u).2.1 (holes u).2.2
  let f := fun u => Classical.choose (owned u)
  have a (u : U) : C (f u) (key u) ∧ part (C (f u)) (D (row u)) :=
    Classical.choose_spec (owned u)
  refine ⟨f,fun u v h => apart _ _ ((a u).2 _ ?_) ((a v).2 _ ?_)⟩
  · rw [h]; exact (a v).1
  rw [← h]; exact (a u).1

def combine (ci : Cover I) (ch : Cover H) : Cover (I ⊕ H) where
  items := ci.items.map Sum.inl ++ ch.items.map Sum.inr
  full k := by cases k <;> simp [ci.full,ch.full]

variable {ct : Cover T} {ci : Cover I} {cj : Cover J} {ch : Cover H}
  {f : I → T → Bool} {d : J → T → Bool} {v : T → Bool} {b : H → T → Bool}

theorem validBits :
    canChange ct (combine ci ch) cj (Sum.elim f b) d v = true ↔
    CoverBy (groups f) (groups d) (meaning v) (groups b) := by
  rw [changeCheck]
  constructor
  · intro h j n t a p
    obtain ⟨i,u,s⟩ := h j n t a
    cases i with
    | inl i => exact (p ⟨i,u,s⟩).elim
    | inr i => exact ⟨i,u,s⟩
  intro h j n t a
  by_cases p : inside (groups f) (groups d j) t
  · obtain ⟨i,u,s⟩ := p
    exact ⟨.inl i,u,s⟩
  obtain ⟨i,u,s⟩ := h j n t a p
  exact ⟨.inr i,u,s⟩

def basisBits (cj : Cover J) (d : J → T → Bool) (sel : H → J → Bool) :=
  fun h t => cj.items.all fun j => !(sel h j) || d j t

theorem basisOK {sel : H → J → Bool} :
    groups (basisBits cj d sel) = family (groups d) (groups sel) := by
  funext h t
  apply propext
  simp only [groups,meaning,basisBits,every,Bool.or_eq_true,family]
  constructor
  · intro k j p
    exact (k j).resolve_left (by simp [p])
  intro k j
  cases p : sel h j
  · exact .inl rfl
  exact .inr (k _ p)

end Koto.Facet
