import RidgeMinimal

namespace Koto.Ridge
open Grove Grove.System
variable {I : Type} {s : System I} {need : Clause s → Prop}

/-- A context may ask any family of pair queries, after seeing a common bid.
Each additional query has Boolean results and at most two reply symbols. -/
def Checks (ban p : s.Rel) := ∀ i x y, ban i x y → ∀ z, (probe [x,y]).ok (p i z)

theorem distinguish {p : s.Rel} (e : s.Closed p) (ban : s.Rel) :
    Checks ban p ↔ ∀ i x y, ban i x y → ¬p i x y := by
  constructor
  · intro h i x y b t
    have xx := (e.eqv i).refl x
    exact (witness _ _).mp (h i x y b x) (by simp [xx,t])
  intro h i x y b z
  apply (witness _ _).mpr
  intro a
  exact h i x y b ((e.eqv i).trans ((e.eqv i).symm (a x (by simp))) (a y (by simp)))

theorem anti {p q : s.Rel} (a : s.Le p q) (b : s.Le q p) : p = q :=
  funext fun i => funext fun x => funext fun y => propext ⟨a i x y,b i x y⟩

/-- Contextual completeness has a least family, with no assumptions of
finite populations or bounded numbers of possible future queries. -/
theorem essential (family : s.Rel → Prop) (ok : ∀ p, family p → Works s need p) :
    (∀ ban, (∃ p, Works s need p ∧ Checks ban p) ↔ ∃ p, family p ∧ Checks ban p) ↔
      ∀ p, Minimal s need p → family p := by
  constructor
  · intro universal' p h
    let ban : s.Rel := fun i x y => ¬ p i x y
    have test : Checks ban p := (distinguish h.1.1.1 ban).mpr fun _ _ _ b t => b t
    obtain ⟨q,v,c⟩ := (universal' ban).mp ⟨p,h.1,test⟩
    have qp : s.Le q p := fun i x y t => Classical.byContradiction fun b =>
      (distinguish (ok q v).1.1 ban).mp c i x y b t
    exact anti qp (h.2 q (ok q v) qp) ▸ v
  intro incl ban
  constructor
  · rintro ⟨p,w,t⟩
    obtain ⟨q,h,b⟩ := below w
    exact ⟨q,incl q h,fun i x y a z =>
      (probe [x,y]).shrink (t i x y a z) (b i z)⟩
  rintro ⟨p,u,v⟩
  exact ⟨p,ok p u,v⟩

variable [DecidableEq s.Atom] (m : s.Menu) (g : Agenda s need)

def included (u v : Clause s) := u.all (fun a => decide (a ∈ v))

theorem subset (u v : Clause s) : included u v = true ↔ s.Le (mem u) (mem v) := by
  simp only [included,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h i x y => h ⟨i,x,y⟩,fun h a => h _ _ _⟩

/-- Prune dominated solutions. Different list orders may still represent
the same scheme. The theorem below compares their denotations. -/
def frontier :=
  let pool := solve m g
  pool.filter fun u => pool.all fun v => !included v u || included u v

theorem kept (u : Clause s) :
    u ∈ frontier m g ↔ u ∈ solve m g ∧ Minimal s need (mem u) := by
  have b := basis m g
  have spec : u ∈ frontier m g ↔ u ∈ solve m g ∧
      ∀ v ∈ solve m g, s.Le (mem v) (mem u) → s.Le (mem u) (mem v) := by
    simp only [frontier,List.mem_filter,List.all_eq_true,← subset]
    have imp (x y : Bool) : ((!x || y) = true) ↔ (x = true → y = true) := by
      cases x <;> cases y <;> decide
    simp only [imp]
  rw [spec]
  constructor
  · rintro ⟨v,w⟩
    refine ⟨v,b.1 u v,fun p h a => ?_⟩
    obtain ⟨x,t,r⟩ := b.2 p h
    have d := w x t (fun i y z k => a i y z (r i y z k))
    exact fun i y z k => r i y z (d i y z k)
  rintro ⟨v,_,t⟩
  exact ⟨v,fun x h => t _ (b.1 x h)⟩

theorem image (p : s.Rel) :
    (∃ u ∈ frontier m g, mem u = p) ↔ Minimal s need p := by
  constructor
  · rintro ⟨u,v,rfl⟩
    exact ((kept m g u).mp v).2
  intro w
  obtain ⟨u,v,b⟩ := (basis m g).2 p w.1
  have e := anti b (w.2 _ ((basis m g).1 u v) b)
  exact ⟨u,(kept m g u).mpr ⟨v,e.symm ▸ w⟩,e⟩

/-- One compiled choice must pass all new tests at once. -/
theorem adapt (accept : s.Rel → Prop)
    (down : ∀ p q, s.Le p q → accept q → accept p) :
    (∃ p, Works s need p ∧ accept p) ↔ ∃ l ∈ frontier m g, accept (mem l) := by
  constructor
  · rintro ⟨p,w,t⟩
    obtain ⟨q,h,b⟩ := below w
    obtain ⟨u,v,e⟩ := (image m g q).mpr h
    exact ⟨u,v,e.symm ▸ down q p b t⟩
  rintro ⟨l,v,w⟩
  exact ⟨mem l,((kept m g l).mp v).2.1,w⟩

end Koto.Ridge
