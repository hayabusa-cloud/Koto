import Init

/-! A path of checkpoints and a private pair of adjacent values at each reader.
No field structure or linearity assumption on the writers. -/
namespace Koto.KeelCode

abbrev World (X : Type) := Nat → X
abbrev Board (X : Type) := Nat → X → X → X
variable {X : Type} {n i j k : Nat} {f : Board X} {s t : World X}

def One (g : X → X) := ∀ ⦃x y⦄, g x = g y → x = y
def Onto (g : X → X) := ∀ y, ∃ x, g x = y
def FiniteWords (X : Type) := ∀ g : X → X, One g → Onto g

theorem uniqueMap {g : X → X} (h : One g) {xs : List X} (d : xs.Nodup) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨e,b⟩ := List.nodup_cons.mp d
    refine List.nodup_cons.mpr ⟨?_,ih b⟩
    intro m
    obtain ⟨y,m,r⟩ := List.mem_map.mp m
    exact e (h r ▸ m)

theorem finiteWords (xs : List X) (full : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    FiniteWords X := by
  intro g h y
  by_cases m : y ∈ xs.map g
  · obtain ⟨x,_,e⟩ := List.mem_map.mp m
    exact ⟨x,e⟩
  have d := List.nodup_cons.mpr ⟨m,uniqueMap h nd⟩
  have b := d.length_le_of_subset (l₂:=xs) (fun _ _ => full _)
  simp at b
  omega

def word (f : Board X) (s : World X) (k : Nat) := f k (s (k-1)) (s k)
def Pair (i : Nat) (s t : World X) := s (i-1) = t (i-1) ∧ s i = t i
def Same (f : Board X) (n : Nat) (s t : World X) :=
  ∀ k, 0 < k → k ≤ n → word f s k = word f t k

/-- Fixed, local, one-symbol postings. All continuations can request any
checkpoint. Rank zero has only one independent checkpoint. -/
def Full (n : Nat) (f : Board X) :=
  ∀ ⦃s t : World X⦄, Same f n s t → ∀ i, i ≤ n → Pair i s t → ∀ j, j ≤ n → s j = t j

structure Law (n : Nat) (f : Board X) : Prop where
  next : ∀ k, 0 < k → k ≤ n → ∀ a, One (f k a)
  prev : ∀ k, 0 < k → k < n → ∀ b, One (fun a => f k a b)

theorem propagate (h : Law n f) (a : Same f n s t) (b : Pair i s t)
    (hi : i ≤ n) (hj : j ≤ n) : s j = t j := by
  by_cases lt : j < i
  · suffices ∀ d, j+d = i-1 → s j = t j from this (i-1-j) (by omega)
    intro d
    induction d generalizing j with
    | zero =>
      intro e
      exact (show j = i-1 by omega).symm ▸ b.1
    | succ d ih =>
      intro e
      have u := ih (j:=j+1) (by omega) (by omega) (by omega)
      have w := a (j+1) (by omega) (by omega)
      simp only [word,Nat.add_sub_cancel,u] at w
      exact h.prev (j+1) (by omega) (by omega) _ w
  suffices ∀ d, i+d ≤ n → s (i+d) = t (i+d) by
    have e := this (j-i) (by omega)
    rwa [show i+(j-i)=j by omega] at e
  intro d
  induction d with
  | zero => exact fun _ => b.2
  | succ d ih =>
    intro le
    have w := a (i+d+1) (by omega) le
    simp only [word,Nat.add_sub_cancel,ih (by omega)] at w
    exact h.next _ (by omega) le _ w

/-- Keep an arbitrary prefix and reproduce every later word. -/
theorem fillRight (s t : World X) (k n : Nat)
    (sur : ∀ j, k < j → j ≤ n → ∀ a, Onto (f j a)) :
    ∃ u : World X, (∀ j, j ≤ k → u j = t j) ∧
      ∀ j, k < j → j ≤ n → word f s j = word f u j := by
  induction n with
  | zero => exact ⟨t,fun _ _ => rfl,fun _ _ _ => by omega⟩
  | succ n ih =>
    by_cases l : k < n+1
    · obtain ⟨v,h,p⟩ := ih fun j a b => sur j a (by omega)
      obtain ⟨x,m⟩ := sur (n+1) l (by omega) (v n) (word f s (n+1))
      refine ⟨fun j => if j = n+1 then x else v j,?_,?_⟩
      · intro j b
        simp [show j ≠ n+1 by omega,h _ b]
      intro j a b
      by_cases e : j = n+1
      · subst j
        simpa [word] using m.symm
      simp only [word,ite_eq_right e,ite_eq_right (show j-1 ≠ n+1 by omega)]
      exact p j a (by omega)
    exact ⟨t,fun _ _ => rfl,fun _ _ _ => by omega⟩

/-- The dual construction changes a prefix while retaining a suffix. -/
theorem fillLeft (s t : World X) (k : Nat)
    (sur : ∀ j, 0 < j → j ≤ k → ∀ b, Onto (fun a => f j a b)) :
    ∃ u : World X, (∀ j, k ≤ j → u j = t j) ∧
      ∀ j, 0 < j → j ≤ k → word f s j = word f u j := by
  induction k generalizing t with
  | zero => exact ⟨t,fun _ _ => rfl,fun _ _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨x,m⟩ := sur (k+1) (by omega) (by omega) (t (k+1)) (word f s (k+1))
    obtain ⟨u,h,p⟩ := ih (fun j => if j = k then x else t j) fun j a b => sur j a (by omega)
    refine ⟨u,fun j b => (h j (by omega)).trans (ite_eq_right (by omega)),?_⟩
    intro j a b
    by_cases e : j = k+1
    · subst j
      simp only [word,Nat.add_sub_cancel,h k (by omega),h (k+1) (by omega),
        ite_eq_right (show k+1 ≠ k by omega)]
      exact m.symm
    exact p j a (by omega)

theorem forward (fin : FiniteWords X) (h : Full n f) (pos : 0 < k) (le : k ≤ n) (a : X) :
    One (f k a) := by
  suffices ∀ d j, j+d = n → 0 < j → ∀ b, One (f j b) from this (n-k) k (by omega) pos a
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j eq p b x y e
    let s := fun l : Nat => if l = j then x else b
    let t := fun l : Nat => if l = j then y else b
    obtain ⟨u,m,r⟩ := fillRight (f:=f) s t j n fun l lt len v =>
      fin _ (ih (n-l) (by omega) l (by omega) (by omega) v)
    have same : Same f n s u := by
      intro l low high
      by_cases q : j < l
      · exact r _ q high
      simp only [word,m l (by omega),m (l-1) (by omega),s,t,ite_eq_right (show l-1 ≠ j by omega)]
      split <;> first | rfl | subst l; exact e
    have z : s 0 = u 0 := by rw [m 0 (by omega)];simp [s,t,Ne.symm (Nat.ne_of_gt p)]
    have g := h same 0 (by omega) ⟨z,z⟩ j (by omega)
    simpa [s,m j (by omega),t] using g

theorem backward (fin : FiniteWords X) (h : Full n f) (pos : 0 < k) (lt : k < n) (b : X) :
    One (fun a => f k a b) := by
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    intro x y e
    let s := fun l : Nat => if l = k-1 then x else b
    let t := fun l : Nat => if l = k-1 then y else b
    obtain ⟨u,m,r⟩ := fillLeft (f:=f) s t (k-1) fun l low high v =>
      fin _ (ih l (by omega) low (by omega) v)
    have same : Same f n s u := by
      intro l low _
      by_cases q : l < k
      · exact r _ low (by omega)
      simp only [word,m l (by omega),m (l-1) (by omega),s,t,ite_eq_right (show l ≠ k-1 by omega)]
      split
      · have z : l = k := by omega
        rw [z]; exact e
      · rfl
    have z : ∀ l, k ≤ l → s l = u l := by
      intro l q
      rw [m l (by omega)]
      simp [s,t,show l ≠ k-1 by omega]
    have g := h same (k+1) lt ⟨z k (by omega),z (k+1) (by omega)⟩ (k-1) (by omega)
    simpa [s,m (k-1) (by omega),t] using g

/-- Every interior publisher is a Latin square. The last publisher
only has to be injective in the checkpoint it introduces. -/
theorem classify (fin : FiniteWords X) : Full n f ↔ Law n f := by
  constructor
  · intro h
    exact ⟨fun _ => forward fin h,fun _ => backward fin h⟩
  intro h _ _ a _ hi b _ hj
  exact propagate h a b hi hj

end Koto.KeelCode
