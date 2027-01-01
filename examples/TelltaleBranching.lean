import TelltaleBound

namespace Koto.Telltale
variable {V : Type} {child : Rel V}

theorem shorter {n : Nat} {x : V} (h : Walk child (n+1) x) : Walk child n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,e,k⟩ := h
    exact ⟨y,e,ih k⟩

theorem truncate {n m : Nat} {x : V} (e : n ≤ m) (h : Walk child m x) :
    Walk child n x := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih (shorter h)

def LocallyFinite (child : Rel V) :=
  ∀ x, ∃ ys : List V, ∀ y, child x y → y ∈ ys

theorem commonBound {x : V} (xs : List V)
    (h : ∀ y, child x y → ∃ n, ¬ Walk child n y) :
    ∃ n, ∀ y ∈ xs, child x y → ¬ Walk child n y := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨m,k⟩ := ih
    by_cases e : child x a
    · obtain ⟨n,g⟩ := h _ e
      refine ⟨max n m,?_⟩
      intro y p d r
      rcases List.mem_cons.mp p with rfl|z
      · exact g (truncate (Nat.le_max_left _ _) r)
      exact k y z d (truncate (Nat.le_max_right _ _) r)
    exact ⟨m,fun y p d => k y ((List.mem_cons.mp p).resolve_left (fun z => e (z ▸ d))) d⟩

theorem boundedHeight (f : LocallyFinite child) {x : V} (a : Falls child x) :
    ∃ n, ¬ Walk child n x := by
  induction a with
  | intro x _ ih =>
    obtain ⟨xs,d⟩ := f x
    obtain ⟨n,h⟩ := commonBound (child:=child) (x:=x) xs ih
    refine ⟨n+1,?_⟩
    rintro ⟨y,e,k⟩
    exact h y (d y e) e k

theorem localSuffices (f : LocallyFinite child) (x : V) :
    refines (core (game child) (start V)) (demand x) ↔
    ∃ n, Solves (game child) (start V) (demand x) n := by
  constructor
  · intro h
    obtain ⟨n,k⟩ := boundedHeight f ((wellFounded _ _).mp h)
    exact ⟨n,(duration _ _ _).mpr k⟩
  rintro ⟨n,h⟩
  exact compose (preserve inside closed n) ((budget _ _).mp h)

end Koto.Telltale
