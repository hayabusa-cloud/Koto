import SkiffRun

/-! The observer learns the first appearance of a public name. Workers
can have no public name, or several workers may announce the same name. -/
namespace Koto.Pennon
open Skiff
variable {E P : Type}

def empty (E : Type) : Mark E := fun _ => False
def add (x : E) (u : Mark E) : Mark E := fun y => y = x ∨ u y

structure Plant (E P : Type) where
  name : E → Option P
  ready : E → Mark E → Prop
  mono : ∀ {e u v}, Sub u v → ready e u → ready e v

namespace Plant
variable (a : Plant E P)

def view (u : Mark E) : Mark P := fun p => ∃ i, u i ∧ a.name i = some p

inductive Run : Mark E → Mark E → Prop where
  | stop (u) : Run u u
  | more {u v i} : Run u v → a.ready i v → Run u (add i v)

abbrev Reach := a.Run (empty E)
def Public (t : Mark P) := ∃ u, a.Reach u ∧ a.view u = t

variable {a} {u v w : Mark E} {s t : Mark P}

theorem Run.keep (h : a.Run u v) : Sub u v := by
  induction h with
  | stop => exact fun _ x => x
  | more _ _ ih => exact fun i x => Or.inr (ih i x)

theorem Run.append (h : a.Run u v) (g : a.Run v w) : a.Run u w := by
  induction g with
  | stop => exact h
  | more _ r ih => exact .more ih r

theorem overlay (h : a.Reach u) (v : Mark E) : a.Run v (SumOf u v) := by
  induction h with
  | stop =>
    rw [show SumOf (empty E) v = v by funext x; simp [SumOf,empty]]
    exact .stop _
  | @more w i _ r ih =>
    rw [show SumOf (add i w) v = add i (SumOf w v) by
      funext x; simp only [SumOf,add,or_assoc]]
    exact .more ih (a.mono (fun _ t => Or.inl t) r)

@[simp] theorem start (a : Plant E P) : a.view (empty E) = empty P := by
  funext p; simp [view,empty]

theorem union (a : Plant E P) (u v) :
    a.view (SumOf u v) = SumOf (a.view u) (a.view v) := by
  funext p
  simp only [view,SumOf,or_and_right,exists_or]

theorem beginAt (a : Plant E P) : a.Public (empty P) := ⟨_,.stop _,a.start⟩

theorem Public.join (h : a.Public s) (g : a.Public t) : a.Public (SumOf s t) := by
  obtain ⟨u,r,rfl⟩ := h
  obtain ⟨v,b,rfl⟩ := g
  exact ⟨_,b.append (overlay r v),a.union _ _⟩

/-- From any representative, replay a witness for the larger observation.
Already performed installations can stutter. -/
theorem extend (h : a.Public s) (l : Sub (a.view v) s) :
    ∃ w, a.Run v w ∧ a.view w = s := by
  obtain ⟨u,r,rfl⟩ := h
  refine ⟨_,overlay r v,?_⟩
  rw [a.union]
  exact funext fun p => propext ⟨fun d => d.elim id (l p),Or.inl⟩

theorem Public.induct {f : Mark P → Prop} (base : f (empty P))
    (next : ∀ u i, a.Public u → ¬u i → a.Public (add i u) → f u → f (add i u))
    (h : a.Public s) : f s := by
  obtain ⟨_,r,rfl⟩ := h
  induction r with
  | stop => rwa [start]
  | @more v i prev ok ih =>
    have z : a.Public (a.view (add i v)) := ⟨_,.more prev ok,rfl⟩
    cases e : a.name i with
    | none =>
      rw [show a.view (add i v) = a.view v by
        funext p; simp [view,add,or_and_right,exists_or,e]]
      exact ih
    | some j =>
      have d : a.view (add i v) = add j (a.view v) := by
        funext p; simp [view,add,or_and_right,exists_or,e,eq_comm]
      rw [d] at z ⊢
      by_cases g : a.view v j
      · rwa [show add j (a.view v) = a.view v by
          funext p; exact propext ⟨fun l => l.elim (fun e => e.symm ▸ g) id,Or.inr⟩]
      exact next _ _ ⟨_,prev,rfl⟩ g z ih

end Plant
end Koto.Pennon
