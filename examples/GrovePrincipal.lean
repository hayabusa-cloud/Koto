import GroveSource

/-! Upward synthesis without choosing report alphabets. A relation says
which subtree inputs a report identifies. Plugging in any fixed sibling
transports those identifications to the parent. -/
namespace Koto.Grove

variable {I X Y U Q R D Z : Type}

/-- Each cut has a downward-closed test on a single report class. -/
structure Test (X : Type) where
  ok : (X → Prop) → Prop
  shrink : ∀ {s t}, ok s → (∀ x, t x → s x) → ok t

def demand (r : Q → X → R) (g : Q → X → Y) (D : Type) : Test X where
  ok := Block r g D
  shrink := by
    rintro s t ⟨o,f,h⟩ sub
    exact ⟨fun x y p w => o x y (sub x p) (sub y w),f,fun x p => h x (sub x p)⟩

/-- For a binary tree use both sets of contexts x ↦ (x,z) and z ↦ (x,z).
Multiple uses and higher-arity contexts are allowed. -/
structure System (I : Type) where
  Val : I → Type
  test : ∀ i, Test (Val i)
  use : ∀ i j, (Val i → Val j) → Prop

namespace System
variable (s : System I)

abbrev Rel := ∀ i, s.Val i → s.Val i → Prop
def Le (p q : s.Rel) := ∀ i x y, p i x y → q i x y

structure Closed (p : s.Rel) : Prop where
  eqv : ∀ i, Equivalence (p i)
  lift : ∀ i j f, s.use i j f → ∀ x y, p i x y → p j (f x) (f y)

def Pass (p : s.Rel) := ∀ i x, (s.test i).ok (p i x)
def Legal (p : s.Rel) := s.Closed p ∧ s.Pass p
def Greatest (p : s.Rel) := s.Legal p ∧ ∀ a, s.Legal a → s.Le a p

/-- Force one identification. Saturate by equivalence and uses.
No quantification over candidate programs or admissible partitions. -/
inductive Force (i : I) (x y : s.Val i) : s.Rel
  | seed : Force i x y i x y
  | refl (j z) : Force i x y j z z
  | symm {j v w} : Force i x y j v w → Force i x y j w v
  | trans {j u v w} : Force i x y j u v → Force i x y j v w → Force i x y j u w
  | lift {j k f v w} : s.use j k f → Force i x y j v w → Force i x y k (f v) (f w)

theorem closedForce (i : I) (x y : s.Val i) : s.Closed (s.Force i x y) :=
  ⟨fun j => ⟨fun z => .refl j z,fun h => .symm h,fun h k => .trans h k⟩,
    fun _ _ _ f _ _ p => .lift f p⟩

theorem leastForce {p : s.Rel} {i : I} {x y : s.Val i}
    (c : s.Closed p) (h : p i x y) : s.Le (s.Force i x y) p := by
  intro j v w a
  induction a with
  | seed => exact h
  | refl k z => exact (c.eqv k).refl z
  | @symm k _ _ _ ih => exact (c.eqv k).symm ih
  | @trans k _ _ _ _ _ m n => exact (c.eqv k).trans m n
  | lift f _ ih => exact c.lift _ _ _ f _ _ ih

def possible : s.Rel := fun i x y => s.Pass (s.Force i x y)

theorem exactPair (i : I) (x y : s.Val i) :
    s.possible i x y ↔ ∃ p, s.Legal p ∧ p i x y := by
  constructor
  · exact fun h => ⟨_,⟨s.closedForce i x y,h⟩,.seed⟩
  rintro ⟨p,⟨c,b⟩,h⟩ j v
  exact (s.test j).shrink (b j v) (s.leastForce c h j v)

theorem maximal {p : s.Rel} (h : s.Legal p) : s.Le p s.possible :=
  fun i x y w => (s.exactPair i x y).mpr ⟨p,h,w⟩

theorem principal : (∃ p, s.Greatest p) ↔ s.Legal s.possible := by
  constructor
  · rintro ⟨p,h,top⟩
    have eq : s.possible = p := by
      funext i x y
      apply propext
      refine ⟨fun w => ?_,s.maximal h i x y⟩
      obtain ⟨q,v,k⟩ := (s.exactPair i x y).mp w
      exact top q v i x y k
    rw [eq]
    exact h
  · exact fun h => ⟨_,h,fun _ w => s.maximal w⟩

theorem conflict {i : I} {x y z : s.Val i} (xy : s.possible i x y)
    (yz : s.possible i y z) (xz : ¬s.possible i x z) :
    ∃ p q, s.Legal p ∧ s.Legal q ∧ ¬∃ r, s.Legal r ∧ s.Le p r ∧ s.Le q r := by
  obtain ⟨p,a,w⟩ := (s.exactPair i x y).mp xy
  obtain ⟨q,b,k⟩ := (s.exactPair i y z).mp yz
  refine ⟨p,q,a,b,?_⟩
  rintro ⟨_,c,u,v⟩
  exact xz (s.maximal c i x z ((c.1.eqv i).trans (u i x y w) (v i y z k)))

/-- A row of the computed relation is the canonical bid. -/
theorem rowBid (h : s.Legal s.possible) (i : I) (x y : s.Val i) :
    s.possible i x = s.possible i y ↔ s.possible i x y := by
  have c := h.1.eqv i
  constructor
  · intro eq
    change (s.possible i x) y
    rw [eq]
    exact c.refl y
  intro eq
  exact funext fun _ => propext ⟨c.trans (c.symm eq),c.trans eq⟩

theorem install (h : s.Legal s.possible) (i : I)
    {r : Q → s.Val i → R} {g : Q → s.Val i → Y} [Inhabited Y] [Inhabited R] [Inhabited D]
    (e : s.test i = demand r g D) :
    Supports (leaf (s.possible i) Y D) r g := by
  apply blocks.mpr
  intro u
  by_cases mem : ∃ x, s.possible i x = u
  · obtain ⟨x,rfl⟩ := mem
    have b := h.2 i x
    rw [e] at b
    exact (demand r g D).shrink b fun y eq => (s.rowBid h i x y).mp eq.symm
  · exact ⟨fun x _ hx => False.elim (mem ⟨x,hx⟩),
      fun _ => default,fun x hx => False.elim (mem ⟨x,hx⟩)⟩

theorem transport (h : s.Legal s.possible) {i j : I}
    {f : s.Val i → s.Val j} (e : s.use i j f) {x y : s.Val i}
    (v : s.possible i x = s.possible i y) :
    s.possible j (f x) = s.possible j (f y) :=
  (s.rowBid h j _ _).mpr (h.1.lift i j f e x y ((s.rowBid h i x y).mp v))

end System

/-- The two unary contexts give a genuine binary merger using only
the two child reports. No raw field is needed at the branch. -/
theorem mergeExists {A C : Type} (a : X → A) (c : Z → C) (b : X × Z → U)
    [Inhabited U] (l : ∀ x y z, a x = a y → b (x,z) = b (y,z))
    (r : ∀ x z w, c z = c w → b (x,z) = b (x,w)) :
    ∃ u : A → C → U, ∀ x z, u (a x) (c z) = b (x,z) := by
  obtain ⟨f,h⟩ := sectionExists (fun v : X × Z => (a v.1,c v.2))
  refine ⟨fun i j => ((f (i,j)).map b).getD default,fun x z => ?_⟩
  obtain ⟨⟨y,w⟩,k,e⟩ := h (x,z)
  simp only at k e
  obtain ⟨i,j⟩ := Prod.mk.inj e
  simp only [k,Option.map_some,Option.getD_some]
  exact (l y x w i).trans (r x w z j)

/-- Compositional bridge. The parent report b is independently specified,
e.g. by the principal calculation. The child exteriors include the
sibling's requested answer and the fixed-parent contexts. -/
theorem assemble {A B C F T : Type} [Inhabited B] [Inhabited F] [Inhabited U]
    {l : Port X Y A B} {r : Port Z T C F}
    {out : Q → X × Z → R} {h : Q → X × Z → Y × T} {b : X × Z → U}
    (p : Supports (leaf b (Y × T) D) out h)
    (wl : Can l (west h)) (er : Can r (east h))
    (keepL : ∀ x y z, l.ask x = l.ask y → b (x,z) = b (y,z))
    (keepR : ∀ x z w, r.ask z = r.ask w → b (x,z) = b (x,w))
    (c : Cross l.ask r.ask h) :
    ∃ u, (join l r u D).ask = b ∧ Supports (join l r u D) out h := by
  obtain ⟨u,v⟩ := mergeExists l.ask r.ask b keepL keepR
  have e : (join l r u D).ask = b := funext fun w => v w.1 w.2
  refine ⟨u,e,?_,cut.mpr ⟨?_,c,wl,er⟩⟩
  · rw [e]
    exact p.1
  · rw [e]
    obtain ⟨k,w⟩ := p.2
    exact ⟨_,needed w⟩

end Koto.Grove
