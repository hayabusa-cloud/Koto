import MosaicBasis

/-! The surviving cones are mandatory in every equivalent representation
by a finite disjunction of positive supports. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

def Thin (p : Order E) (s : Basis E) :=
  s.Pairwise fun a b => ¬ Subsumes p a b ∧ ¬ Subsumes p b a

def Equiv (p : Order E) (s t : Basis E) :=
  ∀ w, p.Cut w → (Allows s w ↔ Allows t w)

theorem irredundant (p : Order E) [DecidableRel p.rel] (s : Basis E) :
    Thin p (reduce p s) := by
  induction s with
  | nil => exact .nil
  | cons x s ih =>
    rw [reduce,insert]
    split
    · exact ih
    next e =>
      refine .cons (fun y m => ?_) (List.Pairwise.filter _ ih)
      obtain ⟨k,h⟩ := List.mem_filter.mp m
      refine ⟨fun a => ?_,fun b => e (List.any_eq_true.mpr ⟨y,k,subsumes_iff.mpr b⟩)⟩
      simp [subsumes_iff.mpr a] at h

theorem Thin.unique (h : Thin p s) (a : x ∈ s) (b : y ∈ s) (d : Subsumes p x y) :
    x = y := by
  induction s with
  | nil => cases a
  | cons z s ih =>
    obtain ⟨e,r⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp a with rfl|m <;> rcases List.mem_cons.mp b with rfl|k
    · rfl
    · exact ((e _ k).1 d).elim
    · exact ((e _ m).2 d).elim
    exact ih r m k

theorem Thin.distinct (h : Thin p s) : (s.map (cone p)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ h
  exact fun {a b} e eq => e.1 (singleton.mpr (fun i u => eq ▸ u))

theorem Thin.required (h : Thin p s) (b : Equiv p s t) :
    s.map (cone p) ⊆ t.map (cone p) := by
  intro u m
  obtain ⟨a,d,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,g,e⟩ := (b _ (closed p a)).mp ⟨a,d,generates p a⟩
  obtain ⟨k,r,f⟩ := (b _ (closed p j)).mpr ⟨j,g,generates p j⟩
  have eq : k = a := h.unique r d (Subsumes.trans f e)
  subst k
  exact List.mem_map.mpr ⟨_,g,funext fun i => propext
    ⟨singleton.mp e i,singleton.mp f i⟩⟩

theorem Thin.least (h : Thin p s) (b : Equiv p s t) : s.length ≤ t.length := by
  simpa using h.distinct.length_le_of_subset (h.required b)

theorem minimum [DecidableRel p.rel] (b : Equiv p s t) :
    (reduce p s).length ≤ t.length :=
  (irredundant p s).least fun w c => (reduce_iff c).trans (b w c)

theorem Thin.fixed [DecidableRel p.rel] (h : Thin p s) : reduce p s = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨d,e⟩ := List.pairwise_cons.mp h
    rw [reduce,ih e,insert]
    split
    next k =>
      obtain ⟨y,m,l⟩ := List.any_eq_true.mp k
      exact ((d _ m).2 (subsumes_iff.mp l)).elim
    have f : s.filter (fun y => !(subsumes p x y)) = s := by
      apply List.filter_eq_self.mpr
      intro y m
      have a := Bool.eq_false_iff.mpr (fun k => (d y m).1 (subsumes_iff.mp k))
      simp [a]
    rw [f]

end Koto.Mosaic
