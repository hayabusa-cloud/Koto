import SextantTable

namespace Koto.Sextant.Table
open Braid

variable {Q V : Type} {s t m l n r : Nat}

/-- Covering allows new initial reports, duplication and arbitrary
changes of question at histories where no client could tell. -/
def Covers (a : Table Q V r s n) (b : Table Q V r t n) :=
  ∀ x, ∃ y, (a.tree x).run = (b.tree y).run

def Transfer (k : Table Q V r (m*r) n) (u : Table Q V r (l*r) n) (f : Fin m → Fin l) :=
  ∀ i, pending k i = pending u (f i)

theorem translate {a : Vector (Q × Fin m) s} {b : Vector (Q × Fin l) t}
    {k : Table Q V r (m*r) n} {u : Table Q V r (l*r) n}
    (onto : ∀ i, ∃ x, (a.get x).2 = i) (h : Covers (.step a k) (.step b u)) :
    ∃ f, Transfer k u f := by
  have can (i : Fin m) : ∃ j : Fin l, pending k i = pending u j := by
    obtain ⟨x,rfl⟩ := onto i
    obtain ⟨y,e⟩ := h x
    exact ⟨(b.get y).2,Tree.residual e⟩
  exact ⟨fun i => Classical.choose (can i),fun i => Classical.choose_spec (can i)⟩

theorem lower {k : Table Q V r (m*r) n} {u : Table Q V r (l*r) n} {f : Fin m → Fin l}
    (sep : ∀ i j, pending k i = pending k j → i = j) (h : Transfer k u f) : m ≤ l := by
  apply (embeds (finSize m) (finSize l)).mp
  exact ⟨f,fun i j e => sep _ _ ((h i).trans ((congrArg (pending u) e).trans (h j).symm))⟩

variable [NeZero r]

theorem nextCover {k : Table Q V r (m*r) n} {u : Table Q V r (l*r) n} {f : Fin m → Fin l}
    (h : Transfer k u f) : Covers k u := by
  intro x
  have e : index (unpack x).1 (unpack x).2 = x := Fin.ext (Nat.mod_add_div x.val r)
  refine ⟨index (f (unpack x).1) (unpack x).2,?_⟩
  have d := congrFun (h (unpack x).1) (unpack x).2
  unfold pending at d
  rwa [e] at d

inductive AtMost : List Nat → List Nat → Prop where
  | nil : AtMost [] []
  | cons {x y : Nat} {xs ys : List Nat} : x ≤ y → AtMost xs ys → AtMost (x::xs) (y::ys)

/-- Every boundary is simultaneously minimal. Spending more at
a different boundary cannot improve any one entry in this vector. -/
theorem minimum {a : Table Q V r s n} (tight : Tight a) {b : Table Q V r t n}
    (h : Covers a b) : AtMost a.widths b.widths := by
  induction tight generalizing t with
  | stop => cases b; exact .nil
  | step onto sep _ ih =>
    cases b
    obtain ⟨_,f⟩ := translate onto h
    exact .cons (lower sep f) (ih (nextCover f))

theorem optimal [DecidableEq Q] [DecidableEq V] (p : Fin s → Tree Q V r n)
    (b : Table Q V r s n) (v : ∀ x, (p x).run = (b.tree x).run) :
    AtMost (emit p).table.widths b.widths :=
  minimum (emit p).minimal (fun x => ⟨x,((emit p).exactAt x).trans (v x)⟩)

end Koto.Sextant.Table
