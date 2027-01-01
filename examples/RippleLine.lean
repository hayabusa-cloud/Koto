import RippleWidth

/-! An unbounded run of arbitrarily chosen permutations needs at most
one address per site at a given receiver. Follow an identity through
the exchanges. To come back it has to leave after the previous take. -/
namespace Koto.RippleLine
open RippleClock RippleBank RippleWidth
variable {A : Type} (src : Nat → A → A)

def tag : Nat → A → A
  | 0,i => i
  | r+1,i => tag r (src r i)

def Linear := ∀ r i j, src r i = src r j → i = j

theorem distinct (lin : Linear src) (r : Nat) :
    ∀ i j, tag src r i = tag src r j → i = j := by
  induction r with
  | zero => exact fun _ _ => id
  | succ n ih => exact fun i j eq => lin n i j (ih _ _ eq)

variable [DecidableEq A] (d : A)

theorem carry (lin : Linear src) (r n : Nat) (le : r+1 ≤ n)
    (i : A) (eq : tag src n i = tag src (r+1) d) : r < clock src d n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : n = r
    · subst n
      have h := distinct src lin (r+1) i d eq
      simp [clock,h]
    have step := ih (by omega) (src n i) eq
    rw [clock]
    split <;> omega

theorem boundedBank (lin : Linear src) (xs : List A) (all : ∀ i, i ∈ xs) (n : Nat) :
    tail (left src d) n 0 ≤ xs.length := by
  apply (optimum src d xs all n _).mp
  let idOf := fun i => tag src (i+1) d
  refine ⟨fun i => xs.idxOf (idOf i),(criterion src d xs all _ _).mpr ?_,
    fun i _ => List.idxOf_lt_length_iff.mpr (all _)⟩
  intro i j lt _ h eq
  have identical : idOf j = idOf i := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all (idOf j))),← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all (idOf i)))]
    simp only [eq]
  exact Nat.not_lt.mpr h (carry src d lin i j lt (src j d) identical)

/-- On the first traversal of a long cycle, no return evidence exists. -/
def walk (f : A → A) : Nat → A → A
  | 0,i => i
  | n+1,i => walk f n (f i)

theorem cold (f : A → A) (r : Nat) (i : A)
    (away : ∀ j < r, walk f j i ≠ d) : clock (fun _ => f) d r i = 0 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    have ne : i ≠ d := away 0 (by omega)
    rw [clock,ite_eq_right ne,ih i (fun j h => away j (by omega)),
      ih (f i) (fun j h => away (j+1) (by omega))]
    rfl

theorem saturated (lo : Nat → Nat) (n : Nat) (none : ∀ r < n, lo r = 0) :
    tail lo n 0 = n := by
  have a := lower lo n _ (separates lo n) _ (address lo n) 0
  have b : demand lo n 0 = n := by
    unfold demand total
    rw [List.filter_eq_self.mpr, List.length_range]
    intro i h
    simp [none i (List.mem_range.mp h)]
  rw [b] at a
  exact Nat.le_antisymm (by unfold tail total; simpa using
    (List.length_filter_le (fun i => decide (0 < stamp lo n i)) (List.range n))) a

theorem sharp (f : A → A) (n : Nat)
    (firstReturn : ∀ j, 0 < j → j < n → walk f j d ≠ d) :
    tail (left (fun _ => f) d) n 0 = n := by
  apply saturated
  intro r h
  exact cold d f r (f d) (fun j lt => firstReturn (j+1) (by omega) (by omega))

/-- A one-way source retained by itself never learns of d's reads. -/
theorem fanout (a : A) (apart : a ≠ d)
    (peer : ∀ r, src r d = a) (own : ∀ r, src r a = a) (n : Nat) :
    tail (left src d) n 0 = n := by
  apply saturated
  intro r m
  clear m
  rw [left,peer]
  induction r with
  | zero => rfl
  | succ r ih => simp [clock,apart,own,ih]

end Koto.RippleLine
