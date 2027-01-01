import BraidTable
import SextantTree

namespace Koto.Sextant
open Braid

/-- Each transition moves to a fresh worker. Its only inputs are
the carried row and the reply. The types of successive rows may differ. -/
inductive Table (Q V : Type) (r : Nat) : Nat → Nat → Type where
  | stop {s : Nat} (a : Vector V s) : Table Q V r s 0
  | step {s m n : Nat} (a : Vector (Q × Fin m) s) (k : Table Q V r (m*r) n) :
      Table Q V r s (n+1)

namespace Table
variable {Q V : Type} {s m n r : Nat}

def tree : {s n : Nat} → Table Q V r s n → Fin s → Tree Q V r n
  | _, _, .stop a, x => .stop (a.get x)
  | _, _, .step a k, x => .ask (a.get x).1 (fun j => k.tree (index (a.get x).2 j))

def pending (k : Table Q V r (m*r) n) (i : Fin m) (j : Fin r) :=
  (k.tree (index i j)).run

def widths : {s n : Nat} → Table Q V r s n → List Nat
  | _, _, .stop _ => []
  | _, _, .step (m:=m) _ k => m :: k.widths

inductive Tight : {s n : Nat} → Table Q V r s n → Prop where
  | stop {s : Nat} {a : Vector V s} : Tight (.stop a)
  | step {s m n : Nat} {a : Vector (Q × Fin m) s} {k : Table Q V r (m*r) n} :
      (∀ i, ∃ x, (a.get x).2 = i) →
      (∀ i j, pending k i = pending k j → i = j) → Tight k → Tight (.step a k)

structure Packed (p : Fin s → Tree Q V r n) where
  table : Table Q V r s n
  exactAt : ∀ x, (table.tree x).run = (p x).run
  minimal : Tight table

variable [NeZero r]

def subproblem (p : Fin s → Tree Q V r (n+1))
    (c : Classes (fun i => (p i).suffix)) (z : Fin (c.count*r)) :=
  (p (c.rep (unpack z).1)).next (unpack z).2

def assemble (p : Fin s → Tree Q V r (n+1))
    (c : Classes (fun i => (p i).suffix)) (b : Packed (subproblem p c)) : Packed p := by
  let a := Vector.ofFn (fun x => ((p x).query,c.send x))
  have row (x) : a.get x = ((p x).query,c.send x) := by simp only [a,Vector.get,Vector.ofFn,Array.getElem_ofFn]; rfl
  have child (i : Fin c.count) : pending b.table i = (p (c.rep i)).suffix := by
    funext j
    unfold pending
    rw [b.exactAt,subproblem,unpackIndex]
    rfl
  refine ⟨.step a b.table,?_,.step ?_ ?_ b.minimal⟩
  · intro x
    rw [tree,row]
    exact Tree.link rfl ((child _).trans (c.recover x))
  · intro i
    exact ⟨c.rep i,by rw [row]; exact c.onto i⟩
  intro i j h
  rw [child,child] at h
  exact (c.onto i).symm.trans ((c.separate _ _ h).trans (c.onto j))

/-- The optimizer recurses on the selected representatives only.
All comparisons, searches and proofs disappear from the resulting table. -/
def emit [DecidableEq Q] [DecidableEq V] :
    {n s : Nat} → (p : Fin s → Tree Q V r n) → Packed p
  | 0, _, p =>
    ⟨.stop (Vector.ofFn fun x => (p x).finish),by
      intro x
      simp only [tree,Vector.get,Vector.ofFn,Array.getElem_ofFn]
      change (Tree.stop (Q:=Q) (r:=r) (p x).finish).run = (p x).run
      cases p x
      rfl,.stop⟩
  | _+1, _, p =>
    let c := (Tree.compareSuffix p).classes
    assemble p c (emit (subproblem p c))

end Table
end Koto.Sextant
