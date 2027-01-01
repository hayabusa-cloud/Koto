import LoomChain

namespace Koto.Loom.Chain

variable {X : Type}

def add (p : Family X) (x : X) : Family X := fun y => p y ∨ y = x

theorem cover {C : Family (Family X)} (lin : line C) (l : List X)
    (h : ∀ x ∈ l, join C x) :
    ∃ p, (C p ∨ p = fun _ => False) ∧ ∀ x ∈ l, p x := by
  induction l with
  | nil => exact ⟨_, .inr rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨p,hp,hx⟩ := h x (by simp)
    obtain ⟨q,hq,hxs⟩ := ih fun y m => h y (.tail _ m)
    have a : sub p q ∨ sub q p := by
      rcases hq with hq|rfl
      · exact lin p q hp hq
      exact .inr fun _ k => False.elim k
    rcases a with a|a
    · exact ⟨q,hq,List.forall_mem_cons.mpr ⟨a _ hx,hxs⟩⟩
    exact ⟨p,.inl hp,List.forall_mem_cons.mpr ⟨hx,fun y m => a _ (hxs y m)⟩⟩

theorem maximal (good : Family (Family X)) (base : good fun _ => False)
    (lim : ∀ C, line C → (∀ p, C p → good p) → good (join C)) :
    ∃ p, good p ∧ ∀ x, good (add p x) → p x := by
  classical
  let extra := fun p : Family X => ∃ x, ¬p x ∧ good (add p x)
  let step := fun p : Family X => if h : extra p then add p h.choose else p
  have inc : ∀ p, sub p (step p) := by
    intro p x hx
    unfold step
    split
    · exact .inl hx
    exact hx
  obtain ⟨p,h,e⟩ := fixed inc
  have inv : ∀ q, Iter step q → good q := by
    intro q t
    induction t with
    | start => exact base
    | @next q _ ih =>
      unfold step
      split
      · rename_i a
        exact a.choose_spec.2
      exact ih
    | limit C l _ ih => exact lim C l ih
  refine ⟨p,inv p h,?_⟩
  intro x gx
  apply Classical.byContradiction
  intro absent
  have a : extra p := ⟨x,absent,gx⟩
  apply a.choose_spec.1
  have k : step p a.choose := by
    simp only [step, dite_eq_left a]
    exact .inr rfl
  rw [e] at k
  exact k

end Koto.Loom.Chain
