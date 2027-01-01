import SkiffNotice

namespace Koto.Skiff
variable {E : Type} {R : Order E} {A : Permit E} {u : Nat → Mark E}

structure Schedule (R : Order E) (A : Permit E) (u : Nat → Mark E) : Prop where
  init : Built R A (u 0)
  move : ∀ n, Run R A (u n) (u (n+1))

theorem Schedule.built (s : Schedule R A u) (n : Nat) : Built R A (u n) := by
  induction n with
  | zero => exact s.init
  | succ n h => exact Run.join h (s.move _)

theorem Schedule.grows (s : Schedule R A u) {n m : Nat} (h : n ≤ m) : Sub (u n) (u m) := by
  induction h with
  | refl => exact fun _ t => t
  | step _ ih => exact fun i t => (s.move _).keep i (ih i t)

def limit (u : Nat → Mark E) : Mark E := fun i => ∃ n, u n i

theorem Schedule.bound (s : Schedule R A u) {v : Mark E} (f : Small v)
    (d : Sub v (limit u)) : ∃ n, Sub v (u n) := by
  obtain ⟨l,g⟩ := f
  suffices q : ∀ k : List E, ∃ n, ∀ x ∈ k, v x → u n x by
    obtain ⟨n,a⟩ := q l
    exact ⟨n,fun x t => a x (g _ t) t⟩
  intro k
  induction k with
  | nil => exact ⟨0,by simp⟩
  | cons j k ih =>
    obtain ⟨b,z⟩ := ih
    by_cases p : v j
    · obtain ⟨c,t⟩ := d _ p
      refine ⟨max b c,?_⟩
      intro x e w
      rcases List.mem_cons.mp e with rfl|e
      · exact s.grows (Nat.le_max_right _ _) _ t
      exact s.grows (Nat.le_max_left _ _) x (z _ e w)
    refine ⟨b,?_⟩
    intro x e w
    exact z _ ((List.mem_cons.mp e).resolve_left (fun f => p (f ▸ w))) w

def Fair (R : Order E) (A : Permit E) (u : Nat → Mark E) :=
  ∀ x, Live R A x → ∀ n, Ready R x (u n) → limit u x

theorem completion (s : Schedule R A u) :
    Fair R A u ↔ ∀ x, limit u x ↔ Live R A x := by
  classical
  refine ⟨fun t x => ⟨fun ⟨n,h⟩ => ⟨_,s.built n,h⟩,fun a => ?_⟩,
    fun t x l _ _ => (t x).mpr l⟩
  suffices k : ∀ n (l : List E), l.length ≤ n → ∀ i,
      Live R A i → (∀ y, R i y → y ∈ l) → limit u i by
    obtain ⟨l,c⟩ := a.built.small
    exact k _ l (Nat.le_refl _) x a c
  intro n
  induction n with
  | zero =>
    intro l b i _ g
    have r := g i (R.self i)
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b)] at r
  | succ n ih =>
    intro l b i d g
    have q : Sub (strict R i) (limit u) := by
      intro y e
      apply ih (l.erase i) _ y (d.past e.1)
      · intro z f
        have ne : z ≠ i := fun v => e.2 (v ▸ f)
        exact (List.mem_erase_of_ne ne).mpr (g _ (R.via e.1 f))
      rw [List.length_erase_of_mem (g _ (R.self i))]
      omega
    obtain ⟨m,r⟩ := s.bound (finalStep d).1.small q
    exact t i d m r

end Koto.Skiff
