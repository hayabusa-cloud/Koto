import LoomRepresentation

namespace Koto.Loom

open Chain

/-- Every proper subset of a prescribed finite obstruction can pass.
The profile can have conflicts of arbitrarily large finite arity. -/
theorem obstruction {I : Type} (l : List I) :
    ∃ n : Network I I History Bool, ∀ s, n.admits s ↔ ¬ sub (members l) s := by
  let p : Profile I := fun s => ¬ sub (members l) s
  have d : Hereditary p := fun _ _ h k i => k (trans i h)
  have f : Finitary p := fun _ k h => k l h (fun _ m => m)
  obtain ⟨n,r⟩ := (representation p).mp ⟨d,f⟩
  exact ⟨n,fun s => by rw [r]⟩

/-- Without finite palettes even a single cell can escape every finite test. -/
theorem unbounded :
    (∀ l : List Nat, ∃ f : Unit → Nat, ∀ r ∈ l, r ≤ f ()) ∧
    ¬ (∃ f : Unit → Nat, ∀ r, r ≤ f ()) := by
  constructor
  · intro l
    induction l with
    | nil => exact ⟨fun _ => 0, by simp⟩
    | cons i l ih =>
      obtain ⟨g,k⟩ := ih
      refine ⟨fun _ => max i (g ()),?_⟩
      intro r m
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_max_left _ _
      exact Nat.le_trans (k _ m) (Nat.le_max_right _ _)
  rintro ⟨f,h⟩
  exact Nat.not_succ_le_self _ (h (f () + 1))

def scan : Option Nat → (Nat → Bool) → Prop
  | none => fun f => ∃ x, f x = true
  | some x => fun f => f x = false

/-- One infinitary reader suffices to break compactness over bits. -/
theorem infinite_reader :
    (∀ l : List (Option Nat), ∃ f, ∀ r ∈ l, scan r f) ∧ ¬ (∃ f, ∀ r, scan r f) := by
  constructor
  · intro l
    obtain ⟨h,a⟩ := unbounded.1 (l.filterMap id)
    let f := fun i => decide (h () < i)
    refine ⟨f,?_⟩
    rintro (_|i) m
    · exact ⟨h () + 1, by simp [f]⟩
    exact decide_eq_false (Nat.not_lt.mpr (a i (List.mem_filterMap.mpr ⟨some i,m,rfl⟩)))
  rintro ⟨f,h⟩
  obtain ⟨i,t⟩ := h none
  exact Bool.false_ne_true ((h (some i) : f i = false).symm.trans t)

end Koto.Loom
