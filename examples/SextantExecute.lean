import SextantChange

namespace Koto.Sextant.Table
open Braid Sounding

/-- An instruction reads a row of the prelinked image. The next
worker may use a different layout and different questions. Only the
new address and the fresh reply are used below the boundary. -/
inductive Exec {X Q V : Type} {r : Nat} (g : Game X Q (Fin r)) :
    {s n : Nat} → Table Q V r s n → Fin s → X → List (Q × Fin r) → X → V → Nat → Prop where
  | stop {s : Nat} {a : Vector V s} {i x v c} :
      Braid.read a i = (v,c) → Exec g (.stop a) i x [] x v c
  | step {s m l n : Nat} {a : Vector (Q × Fin m) s} {k : Table Q V r (m*r) n}
      {u : Table Q V r (l*r) n} {f : Fin m → Fin l} {i x y z q h j w v c d} :
      Transfer k u f → Braid.read (redirect a f) i = ((q,h),d) → g.step x q j y →
      Exec g u (index h j) y w z v c →
      Exec g (.step a k) i x ((q,j)::w) z v (d+c)

variable {X Q V : Type} {r s n : Nat} {g : Game X Q (Fin r)}
  {a : Table Q V r s n} {i : Fin s} {x y : X} {w : List (Q × Fin r)} {v : V} {c : Nat}

theorem exactCost (e : Exec g a i x w y v c) : w.length = n ∧ c = n+1 := by
  induction e with
  | stop h => cases h; exact ⟨rfl,rfl⟩
  | step _ readRow _ _ ih =>
    rw [fetch] at readRow
    cases readRow
    exact ⟨congrArg Nat.succ ih.1,by omega⟩

theorem realization (e : Exec g a i x w y v c) :
    ∃ t, Admits g x t ∧ (a.tree i).run t = v := by
  induction e with
  | stop h =>
    cases h
    obtain ⟨t,k⟩ := habitat g _
    exact ⟨t,k,rfl⟩
  | @step s m l n a k u f i x y z q h j w v c d changeRow readRow step _ ih =>
    rw [fetch] at readRow
    cases readRow
    obtain ⟨t,b,h⟩ := ih
    obtain ⟨t',b',e,l⟩ := extend step b
    refine ⟨t',b',?_⟩
    rw [tree,Tree.run,e,l]
    exact (congrFun (congrFun (changeRow (a.get i).2) j) t).trans h

/-- A legal reply always leaves an executable suffix. This is a
totality statement in the game model, without a transport fairness claim. -/
theorem progress (g : Game X Q (Fin r)) (a : Table Q V r s n) (i : Fin s) (x : X) :
    ∃ w y v c, Exec g a i x w y v c := by
  induction a generalizing x with
  | stop a => exact ⟨_,_,_,_,.stop rfl⟩
  | step a k ih =>
    obtain ⟨j,y,e⟩ := g.total x (a.get i).1
    obtain ⟨w,z,v,c,h⟩ := ih (index (a.get i).2 j) y
    exact ⟨_,_,_,_,.step (f:=id) (fun _ => rfl) (fetch a id i) e h⟩

def observes (g : Game X Q (Fin r)) (view : V → Bool) (p : Tree Q V r n) (x : X) :=
  ∀ t, Admits g x t → view (p.run t) = g.due x

theorem preserve [NeZero r] [DecidableEq Q] [DecidableEq V]
    (p : Fin s → Tree Q V r n) (view : V → Bool) (ok : observes g view (p i) x)
    (e : Exec g (emit p).table i x w y v c) :
    view v = g.due x ∧ w.length = n ∧ c = n+1 := by
  obtain ⟨t,h,l⟩ := realization e
  rw [(emit p).exactAt] at l
  exact ⟨l ▸ ok t h,exactCost e⟩

end Koto.Sextant.Table
