import PennonBinary
import SkiffPolicy

namespace Koto.Pennon
open Skiff
variable {E P K W : Type}

def expose (d : Law E K W) (names : E → Option P) : Plant E P :=
  { direct d with name := names }

def Owners (names : E → Option P) :=
  ∀ i j p, names i = some p → names j = some p → i = j

def Closed (f : Family P) := ∀ {u v}, f u → f v → f (Meet u v)

variable {d : Law E K Unit} {names : E → Option P} {u v : Mark E}

theorem restrict (h : (direct d).Reach u) (q : (direct d).Reach v) :
    (direct d).Reach (Meet u v) := by
  induction h with
  | stop =>
    rw [show Meet (empty E) v = empty E by funext i; simp [Meet,empty]]
    exact .stop _
  | @more s i _ g ih =>
    by_cases m : v i
    · rw [show Meet (add i s) v = add i (Meet s v) by
        funext j; by_cases e : j = i <;> simp [Meet,add,e,m]]
      refine .more ih ?_
      intro k
      obtain ⟨_,l⟩ := g k
      obtain ⟨_,r⟩ := entered q m k
      refine ⟨(),fun j => ⟨(l j).1,?_⟩⟩
      intro n
      by_cases e : v j
      · exact (l j).2 fun z => n (Or.imp id (fun t => ⟨t,e⟩) z)
      exact (r j).2 e
    rwa [show Meet (add i s) v = Meet s v by
      funext j; by_cases e : j = i <;> simp [Meet,add,e,m]]

theorem unary (o : Owners names) : Closed (expose d names).Public := by
  rintro _ _ ⟨u,g,rfl⟩ ⟨v,q,rfl⟩
  have forget {t} (h : (expose d names).Reach t) : (direct d).Reach t := by
    induction h with
    | stop => exact .stop _
    | more _ r ih => exact .more ih r
  have visible {t} (h : (direct d).Reach t) : (expose d names).Reach t := by
    induction h with
    | stop => exact .stop _
    | more _ r ih => exact .more ih r
  refine ⟨_,visible (restrict (forget g) (forget q)),?_⟩
  funext p; apply propext
  constructor
  · exact fun ⟨i,⟨x,y⟩,e⟩ => ⟨⟨i,x,e⟩,⟨i,y,e⟩⟩
  rintro ⟨⟨i,x,e⟩,⟨j,y,f⟩⟩
  exact ⟨i,⟨x,(o i j p e f).symm ▸ y⟩,e⟩

/-- A single veto suffices at a blocked cut. Start with one finite
witness and intersect away every port that can be avoided. -/
theorem single {a : Plant E P} (h : Closed a.Public) : Width a.Public Unit := by
  classical
  intro i u g
  by_cases e : ∃ v, a.Public v ∧ v i
  · obtain ⟨v,r,m⟩ := e
    have one : ∃ j, ¬add i u j ∧ ∀ t, a.Public t → t i → t j := by
      apply Classical.byContradiction
      intro z
      have shrink (l : List P) : ∃ t, a.Public t ∧ t i ∧ Sub t v ∧
          ∀ j ∈ l, t j → add i u j := by
        induction l with
        | nil => exact ⟨_,r,m,fun _ x => x,by simp⟩
        | cons j l ih =>
          obtain ⟨t,b,d,k,o⟩ := ih
          by_cases w : add i u j
          · exact ⟨t,b,d,k,fun q ql y => (List.mem_cons.mp ql).elim
              (fun eq => eq.symm ▸ w) (fun ql => o _ ql y)⟩
          have no : ¬∀ s, a.Public s → s i → s j := fun t => z ⟨j,w,t⟩
          obtain ⟨s,n⟩ := Classical.not_forall.mp no
          obtain ⟨q,n⟩ := Classical.not_imp.mp n
          obtain ⟨f,n⟩ := Classical.not_imp.mp n
          refine ⟨_,h b q,⟨d,f⟩,fun i y => k i y.1,?_⟩
          intro p pl y
          exact o p ((List.mem_cons.mp pl).resolve_left fun eq => n (eq ▸ y.2)) y.1
      obtain ⟨l,b⟩ := (Plant.recover.mp r).1
      obtain ⟨_,q,x,k,t⟩ := shrink l
      exact g.2.2 (join_add g.1 q x fun j y => t j (b _ (k _ y)) y)
    obtain ⟨j,w,t⟩ := one
    exact ⟨fun _ => some j,fun s q y => ⟨(),j,rfl,w,t s q y⟩⟩
  exact ⟨fun _ => none,fun v r m => (e ⟨v,r,m⟩).elim⟩

theorem threshold {a : Plant E P} :
    (∃ d : Law P (Mark P) Unit, (direct d).Public = a.Public) ↔ Closed a.Public := by
  constructor
  · rintro ⟨z,r⟩
    rw [← r]
    exact unary (d := z) (names := some) fun _ _ _ x y => Option.some.inj (x.trans y.symm)
  exact fun h => eliminate.mpr (single h)

end Koto.Pennon
