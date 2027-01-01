import LoomLink

namespace Koto.Loom

open Chain

variable {I E W D : Type} (n : Network I E W D)

/-- Sender locality is contravariant in available information. One can
splice rows from different legal codes if each chosen row dominates all
available rows on that wire. This premise can fail at bounded width. -/
def Dominates (e : E) (c : Code E W D) :=
  ∀ d, n.Legal d → ∀ x y, c (e,x) = c (e,y) → d (e,x) = d (e,y)

theorem splice (h : ∀ e, ∃ c, n.Legal c ∧ Dominates n e c)
    (base : ∃ c, n.Legal c) :
    ∃ c, n.Legal c ∧ ∀ e, Dominates n e c := by
  let c : Code E W D := fun a => (h a.1).choose a
  have all : ∀ e, Dominates n e c := fun e => (h e).choose_spec.2
  refine ⟨c,⟨fun e x => (h e).choose_spec.1.1 e x,?_,?_⟩,all⟩
  · intro e x y k
    apply (h e).choose_spec.1.2.1 e x y
    rcases k with a|⟨a,m⟩
    · exact .inl a
    exact .inr ⟨a,fun f l => all f _ (h e).choose_spec.1 x y (m f l)⟩
  intro q k
  obtain ⟨d,u⟩ := base
  obtain ⟨e,m,z⟩ := u.2.2 q k
  exact ⟨e,m,fun a => z (all e d u _ _ a)⟩

def Thin (W : Type) := ∀ x y z : W, x = y ∨ x = z ∨ y = z

theorem greatest (small : Thin W) (base : ∃ c, n.Legal c) :
    ∃ c, n.Legal c ∧ ∀ e, Dominates n e c := by
  apply splice n _ base
  intro e
  by_cases h : ∃ d, n.Legal d ∧ ∃ x y, d (e,x) ≠ d (e,y)
  · obtain ⟨d,k,x,y,z⟩ := h
    have two (w : W) : x = w ∨ y = w :=
      (small x y w).resolve_left (by rintro rfl; exact z rfl)
    refine ⟨d,k,?_⟩
    intro a _ u v m
    rcases two u with rfl|rfl <;> rcases two v with t|t <;> rw [← t] at m ⊢
    · exact False.elim (z m)
    exact False.elim (z m.symm)
  obtain ⟨d,k⟩ := base
  exact ⟨d,k,fun a g x y _ => Classical.byContradiction fun b => h ⟨a,g,x,y,b⟩⟩

theorem principal (small : Thin W) (base : ∃ c, n.Legal c) :
    ∃ t : Family I, ∀ s, n.admits s ↔ sub s t := by
  obtain ⟨c,h,u⟩ := greatest n small base
  refine ⟨n.service c,?_⟩
  intro s
  constructor
  · rintro ⟨d,k,v⟩ i m q b
    obtain ⟨e,l,z⟩ := v i m q b
    exact ⟨e,l,fun g => z (u e d k _ _ g)⟩
  exact fun k => ⟨c,h,k⟩

/-- Two histories never suffice for a nontrivial conflict, irrespective
of the number of offers, their capacities, or the number of relays. -/
theorem sharp (E W D : Type) (i j : I) (a : i ≠ j) :
    ∃ m : Network I I History Bool, ∀ n : Network I E W D, Thin W → n.admits ≠ m.admits := by
  obtain ⟨m,b⟩ := obstruction [i,j]
  refine ⟨m,?_⟩
  intro k small eq
  have left : k.admits (fun x => x = i) := by
    rw [eq,b]
    exact fun h => a (h j (by simp [members])).symm
  have right : k.admits (fun x => x = j) := by
    rw [eq,b]
    exact fun h => a (h i (by simp [members]))
  obtain ⟨t,p⟩ := principal k small (let ⟨c,u,_⟩ := left; ⟨c,u⟩)
  have both : k.admits (members [i,j]) := by
    apply (p _).mpr
    intro x h
    rcases List.mem_cons.mp h with rfl|q
    · exact (p _).mp left _ rfl
    exact (p _).mp right _ (List.mem_singleton.mp q)
  exact (b _).mp (eq ▸ both) (fun _ l => l)

end Koto.Loom
