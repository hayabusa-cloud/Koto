import SoundingCut
import FacetFrame

namespace Koto.Sounding
open Facet
variable {U T I X Q R C : Type} {H : U → Type}
  {es : (I → Inputs U T) → Prop} {f : Reach.Code U T H}

/-- A forbidden family is a disjunction of ways to distinguish two
members. The selected bit must work across all assigned families. -/
def Hits (W : Reach.Marks U T H) (es : (I → Inputs U T) → Prop) :=
  ∀ u, es u → ∃ i j, Reach.Witness W (u i) (u j)

def Allocated (H : U → Type) (es : (I → Inputs U T) → Prop) :=
  ∃ W : Reach.Marks U T H, Reach.Apart W ∧ Hits W es

theorem attribution (m : ∀ i, Merges (f i)) (c : Colors es (Reach.words f)) :
    Reach.Apart (Reach.marks f) ∧ Hits (Reach.marks f) es := by
  have h : Reach.Separates (fun a b => Reach.words f a ≠ Reach.words f b) f :=
    fun _ _ k => k
  obtain ⟨k,b⟩ := Reach.necessity m h
  refine ⟨k,fun u e => ?_⟩
  obtain ⟨i,j,t⟩ := c u e
  exact (b _ _ t).elim (fun r => ⟨i,j,r⟩) (fun r => ⟨j,i,r⟩)

theorem encode {w : Reach.Marks U T H} (a : Reach.Apart w) (h : Hits w es) :
    Colors es (Reach.words (Reach.realize w)) := by
  intro u b
  obtain ⟨i,j,t⟩ := h u b
  have k : Reach.Covers w (Reach.Witness w) := fun _ _ l => .inl l
  exact ⟨i,j,Reach.sound a k _ _ t⟩

def Within (g : Game X Q R) (n : Nat) (a : Cut C (Inputs U T) X) (H : U → Type) :=
  ∃ f : Reach.Code U T H, (∀ i, Merges (f i)) ∧ Installed g n a (Reach.words f)

theorem budget [Nonempty Q] {g : Game X Q R} {n : Nat} {a : Cut C (Inputs U T) X} :
    Within g n a H ↔ Allocated H (edges g n a) := by
  constructor
  · rintro ⟨f,m,h⟩
    exact ⟨Reach.marks f,attribution m (handoff.mp (install.mp h))⟩
  rintro ⟨w,d,h⟩
  exact ⟨Reach.realize w,fun _ _ _ => report,install.mpr (handoff.mpr (encode d h))⟩

theorem shared [Nonempty Q] {g : Game X Q R} {n : Nat} {a : Cut C (Inputs U T) X}
    {D Y R' : Type} {g' : Game Y Q R'} {b : Cut D (Inputs U T) Y} :
    (∃ f : Reach.Code U T H, (∀ i, Merges (f i)) ∧
      Installed g n a (Reach.words f) ∧ Installed g' n b (Reach.words f)) ↔
    Allocated H (fun u => edges g n a u ∨ edges g' n b u) := by
  constructor
  · rintro ⟨f,m,h⟩
    exact ⟨Reach.marks f,attribution m (publicChoice.mp h)⟩
  rintro ⟨w,d,h⟩
  exact ⟨Reach.realize w,fun _ _ _ => report,publicChoice.mpr (encode d h)⟩

/-- No remaining round and a unique promised bit per context and
input give the previous, pair-based semantic problem exactly. -/
def snapshot (legal : C → Inputs U T → Prop) (old : Inputs U T → I)
    (view : C → Inputs U T → Bool) : Cut (C × I) (Inputs U T) Bool :=
  fun c a b => legal c.1 a ∧ old a = c.2 ∧ view c.1 a = b

def still : Game Bool Unit Unit where
  due := id
  step b _ _ v := v = b
  total b _ := ⟨(),b,rfl⟩
  keep := id

theorem atZero {legal : C → Inputs U T → Prop} {old : Inputs U T → I}
    {view : C → Inputs U T → Bool} :
    Installed still 0 (snapshot legal old view) (Reach.words f) ↔
      Reach.Decodes legal old view f := by
  rw [install]
  constructor
  · intro w
    have h := fun c i m => zero.mp (w (c,i) m)
    exact ⟨fun c i m => Classical.choose (h c i m),fun c a l =>
      Eq.symm (Classical.choose_spec (h c (old a) (Reach.words f a)) (view c a)
        ⟨a,⟨l,rfl,rfl⟩,rfl⟩)⟩
  rintro ⟨v,r⟩ ⟨c,i⟩ m
  apply give
  refine ⟨v c i m,?_⟩
  rintro x ⟨a,⟨l,e,t⟩,s⟩
  change old a = i at e
  change view c a = x at t
  subst x i m
  exact Eq.symm (r c a l)

end Koto.Sounding
