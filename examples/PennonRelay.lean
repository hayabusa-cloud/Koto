import PennonWidth
import BraidGraph

namespace Koto.Pennon.Relay
open Skiff Braid
variable {P E : Type}
abbrev Node (P : Type) := P ⊕ List P
def flags (u : Mark (Node P)) : Mark P := fun i => u (.inl i)

def clause (c : Cover P) (f : Family P) (i : P) (xs : List P) :=
  xs.Sublist c.items ∧ i ∉ xs ∧ ∀ v, f v → v i → ∃ j ∈ xs, v j

/-- A helper hears either the head port or the helper for the tail.
For public ports either word has the same meaning. -/
def law (c : Cover P) (f : Family P) : Law (Node P) (List P) Bool
  | .inl i, xs, _, j, b => clause c f i xs → j = .inr xs → b = true
  | .inr [], _, _, _, _ => False
  | .inr (p::t), _, w, j, b =>
    (p::t).Sublist c.items ∧ (j = (if w then .inl p else .inr t) → b = true)

def net (c : Cover P) (f : Family P) : Plant (Node P) P :=
  {direct (law c f) with name := Sum.elim some (fun _ => none)}

variable {c : Cover P} {f : Family P} {u : Mark (Node P)} {i : P}

theorem view : (net c f).view u = flags u := by
  funext p; apply propext
  constructor
  · rintro ⟨j,h,e⟩
    cases j with
    | inl j => exact Option.some.inj e ▸ h
    | inr => contradiction
  exact fun h => ⟨.inl p,h,rfl⟩

theorem port : (net c f).ready (.inl i) u ↔
    ∀ xs, clause c f i xs → u (.inr xs) := by
  constructor
  · intro g xs r
    obtain ⟨w,t⟩ := g xs
    exact Classical.byContradiction fun h => Bool.false_ne_true
      ((t (.inr xs)).2 (fun k => h (k.resolve_left (by simp))) r rfl)
  exact fun g xs => ⟨true,fun j => ⟨fun _ _ => rfl,fun no r e =>
    (no (Or.inr (e.symm ▸ g xs r))).elim⟩⟩

def pre (p : P) (t : List P) (b : Bool) : Node P := if b then .inl p else .inr t

theorem helper {p : P} {t : List P} : (net c f).ready (.inr (p::t)) u ↔
    (p::t).Sublist c.items ∧ (flags u p ∨ u (.inr t)) := by
  constructor
  · intro g
    obtain ⟨w,b⟩ := g []
    have x : u (pre p t w) := by
      apply Classical.byContradiction
      intro n
      have h : pre p t w ≠ .inr (p::t) := by
        cases w <;> simp [pre]
      exact Bool.false_ne_true (((b _).2 (fun m => n (m.resolve_left h))).2 rfl)
    exact ⟨(b (.inl p)).1.1,by cases w; exact Or.inr x; exact Or.inl x⟩
  rintro ⟨l,d⟩ _
  have z : ∃ w, u (pre p t w) := d.elim (fun m => ⟨true,m⟩) (fun m => ⟨false,m⟩)
  obtain ⟨w,x⟩ := z
  refine ⟨w,fun j => ⟨⟨l,fun _ => rfl⟩,fun m => ⟨l,?_⟩⟩⟩
  intro e
  exact (m (Or.inr ((show j = pre p t w from e).symm ▸ x))).elim

theorem evidence (h : (net c f).Reach u) {xs} (m : u (.inr xs)) :
    xs.Sublist c.items ∧ ∃ j ∈ xs, flags u j := by
  induction h generalizing xs with
  | stop => contradiction
  | @more v x _ g ih =>
    rcases m with rfl|t
    · cases xs with
      | nil =>
        obtain ⟨_,k⟩ := g []
        exact False.elim (k (.inr [])).1
      | cons p l =>
        obtain ⟨s,a|b⟩ := helper.mp g
        · exact ⟨s,p,by simp,Or.inr a⟩
        obtain ⟨_,j,w,z⟩ := ih b
        exact ⟨s,j,List.mem_cons_of_mem _ w,Or.inr z⟩
    obtain ⟨s,j,w,z⟩ := ih t
    exact ⟨s,j,w,Or.inr z⟩

theorem sound {a : Plant E P} (h : (net c a.Public).Reach u) : a.Public (flags u) := by
  classical
  induction h with
  | stop => exact a.beginAt
  | @more v x r g ih =>
    cases x with
    | inr xs =>
      rwa [show flags (add (.inr xs) v) = flags v by funext i; simp [flags,add]]
    | inl i =>
      rw [show flags (add (.inl i) v) = add i (flags v) by funext j; simp [flags,add]]
      apply Classical.byContradiction
      intro no
      let xs := c.items.filter fun j => decide (¬add i (flags v) j)
      have mem (j) : j ∈ xs ↔ ¬add i (flags v) j := by simp [xs,c.full]
      have d : clause c a.Public i xs := by
        refine ⟨List.filter_sublist,fun e => (mem i).mp e (Or.inl rfl),?_⟩
        intro t q b
        apply Classical.byContradiction
        intro z
        exact no (join_add ih q b fun j m =>
          Classical.byContradiction fun n => z ⟨j,(mem _).mpr n,m⟩)
      obtain ⟨_,j,m,b⟩ := evidence r (port.mp g xs d)
      exact (mem _).mp m (Or.inr b)

end Koto.Pennon.Relay
