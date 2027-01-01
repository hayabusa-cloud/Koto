import PennonRelay

namespace Koto.Pennon.Relay
open Skiff Braid
variable {P E : Type} {c : Cover P} {f : Family P} {u : Mark (Node P)}

def subsets : List P → List (List P)
  | [] => [[]]
  | x::xs => let r := subsets xs; r ++ r.map (x :: ·)

theorem listed {l t : List P} (h : l.Sublist t) : l ∈ subsets t := by
  induction h with
  | slnil => simp [subsets]
  | cons _ _ ih => exact List.mem_append.mpr (Or.inl ih)
  | cons_cons x _ ih => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

/-- Only finitely many of the syntactic names can ever be active. -/
theorem bounded (h : (net c f).Reach u) : ∀ x, u x →
    x ∈ c.items.map Sum.inl ++ (subsets c.items).map Sum.inr := by
  intro x g
  cases x with
  | inl i => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,c.full i,rfl⟩))
  | inr t => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨t,listed (evidence h g).1,rfl⟩))

theorem raiseOne {xs : List P} (l : xs.Sublist c.items) (hit : ∃ j ∈ xs, flags u j) :
    ∃ v, (net c f).Run u v ∧ flags v = flags u ∧ v (.inr xs) := by
  induction xs with
  | nil => simp at hit
  | cons p t ih =>
    have ready : ∃ v, (net c f).Run u v ∧ flags v = flags u ∧
        (flags v p ∨ v (.inr t)) := by
      obtain ⟨j,m,h⟩ := hit
      rcases List.mem_cons.mp m with rfl|d
      · exact ⟨_,.stop _,rfl,Or.inl h⟩
      obtain ⟨v,g,e,b⟩ := ih ((List.tail_sublist (p::t)).trans l) ⟨_,d,h⟩
      exact ⟨v,g,e,Or.inr b⟩
    obtain ⟨v,g,e,b⟩ := ready
    refine ⟨_,g.more (helper.mpr ⟨l,b⟩),?_,Or.inl rfl⟩
    rw [← e]; funext i; simp [flags,add]

theorem raiseAll (ts : List (List P)) (u : Mark (Node P)) :
    ∃ v, (net c f).Run u v ∧ flags v = flags u ∧
      ∀ l ∈ ts, l.Sublist c.items → (∃ j ∈ l, flags u j) → v (.inr l) := by
  induction ts with
  | nil => exact ⟨_,.stop _,rfl,by simp⟩
  | cons l ts ih =>
    obtain ⟨v,g,e,d⟩ := ih
    by_cases h : l.Sublist c.items ∧ ∃ j ∈ l, flags u j
    · obtain ⟨w,r,z,t⟩ := raiseOne (f := f) (u := v) h.1 (by rw [e]; exact h.2)
      refine ⟨_,g.append r,z.trans e,?_⟩
      intro x m a b
      rcases List.mem_cons.mp m with rfl|q
      · exact t
      exact r.keep _ (d x q a b)
    refine ⟨_,g,e,?_⟩
    intro x m a b
    exact d x ((List.mem_cons.mp m).resolve_left (by rintro rfl;exact h ⟨a,b⟩)) a b

/-- Two choices suffice for every finite public interface, including
ones with no direct implementation at that width. -/
theorem binary (a : Plant E P) (c : Cover P) : (net c a.Public).Public = a.Public := by
  funext s; apply propext
  constructor
  · rintro ⟨u,h,rfl⟩
    rw [view]; exact sound h
  intro r
  apply r.induct (Plant.beginAt _)
  rintro x i _ _ q ⟨v,b,e⟩
  rw [view] at e
  obtain ⟨w,g,d,z⟩ := raiseAll (c := c) (f := a.Public) (subsets c.items) v
  have h : (net c a.Public).ready (.inl i) w := by
    apply port.mpr
    intro l t
    obtain ⟨j,m,k⟩ := t.2.2 _ q (Or.inl rfl)
    exact z l (listed t.1) t.1 ⟨j,m,by
      rw [e]; exact k.resolve_left (fun y => t.2.1 (y ▸ m))⟩
  refine ⟨_,(b.append g).more h,?_⟩
  rw [view,← e,← d]
  funext j; simp [flags,add]

end Koto.Pennon.Relay
