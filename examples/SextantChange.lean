import SextantMinimum

namespace Koto.Sextant.Table
open Braid

variable {Q V : Type} {s m l r n : Nat}
  {k : Table Q V r (m*r) n} {u : Table Q V r (l*r) n}

theorem through {w : Nat} {v : Table Q V r (w*r) n} {f : Fin m → Fin l} {h : Fin l → Fin w}
    (a : Transfer k u f) (b : Transfer u v h) : Transfer k v (h ∘ f) :=
  fun i => (a i).trans (b (f i))

def redirect (a : Vector (Q × Fin m) s) (f : Fin m → Fin l) :=
  Vector.ofFn fun x => ((a.get x).1,f (a.get x).2)

theorem fetch (a : Vector (Q × Fin m) s) (f : Fin m → Fin l) (x : Fin s) :
    read (redirect a f) x = (((a.get x).1,f (a.get x).2),1) := by
  simp only [Braid.read,redirect,Vector.get,Vector.ofFn,Array.getElem_ofFn]
  rfl

theorem relink (a : Vector (Q × Fin m) s) {f : Fin m → Fin l} (h : Transfer k u f)
    (x : Fin s) : ((step a k).tree x).run = ((step (redirect a f) u).tree x).run := by
  have e := congrArg Prod.fst (fetch a f x)
  change (redirect a f).get x = _ at e
  rw [tree,tree,e]
  exact Tree.link rfl (h _)

section Build
variable [NeZero r] [DecidableEq Q] [DecidableEq V]

def accepts (k : Table Q V r (m*r) n) (u : Table Q V r (l*r) n) (i : Fin m) (j : Fin l) :=
  (List.finRange r).all fun a => Tree.agrees (k.tree (index i a)) (u.tree (index j a))

theorem acceptsIff (i : Fin m) (j : Fin l) :
    accepts k u i j = true ↔ pending k i = pending u j := by
  simp only [accepts,List.all_eq_true,List.mem_finRange,forall_const,Tree.agreesIff]
  exact ⟨fun h => funext h,fun h a => congrFun h a⟩

variable [NeZero l]

def candidate (k : Table Q V r (m*r) n) (u : Table Q V r (l*r) n) (i : Fin m) :=
  ((List.finRange l).find? (accepts k u i)).getD 0

theorem selected (h : ∃ f, Transfer k u f) : Transfer k u (candidate k u) := by
  obtain ⟨f,t⟩ := h
  intro i
  unfold candidate
  cases e : (List.finRange l).find? (accepts k u i) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp e _ (List.mem_finRange (f i)))
      ((acceptsIff _ _).mpr (t i)))
  | some j => exact (acceptsIff _ _).mp (List.find?_some e)

def plan (k : Table Q V r (m*r) n) (u : Table Q V r (l*r) n) :=
  let f := candidate k u
  if (List.finRange m).all (fun i => accepts k u i (f i)) then some (Vector.ofFn f) else none

theorem plans : (plan k u).isSome = true ↔ ∃ f, Transfer k u f := by
  simp only [plan]
  split
  · rename_i e
    exact ⟨fun _ => ⟨candidate k u,fun i => (acceptsIff _ _).mp
      (List.all_eq_true.mp e _ (List.mem_finRange i))⟩,fun _ => rfl⟩
  rename_i e
  exact ⟨fun h => by contradiction,fun h => False.elim (e (List.all_eq_true.mpr
    (fun i _ => (acceptsIff _ _).mpr (selected h i))))⟩

theorem planned {v : Vector (Fin l) m} (e : plan k u = some v) : Transfer k u v.get := by
  have p := selected (k:=k) (u:=u) (plans.mp (by rw [e]; rfl))
  simp only [plan] at e
  split at e
  · cases e
    intro i
    simp only [Vector.get,Vector.ofFn,Array.getElem_ofFn]
    exact p i
  contradiction

end Build
end Koto.Sextant.Table
