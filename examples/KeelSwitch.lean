import KeelTrace

/-! Determine precisely when a change of stored representations
is invisible at the minimum read footprint. -/
namespace Koto.KeelSwitch
open KeelCode KeelCut KeelRead KeelTrace

variable {X : Type} {n k : Nat} {d f h : Board X}

/-- Two possible installations, with no tag or other observation.
This quantifies over every request, including ones made after seeing
the total. -/
def Silent (n : Nat) (d f h : Board X) :=
  ∀ (s t : World X) i, i ≤ n → Pair i s t → ∀ g,
    (∀ j, needs n i g j → word f s j = word h t j) → Agrees n d g s t

def Refines (n : Nat) (d f h : Board X) :=
  ∀ k, 0 < k → k ≤ n → ∀ a b x y, f k a b = h k x y →
    (if k = n then b else d k a b) = (if k = n then y else d k x y)

theorem sufficient (p : Steps X) (keep : Refines n p.delta f h) :
    Silent n p.delta f h := by
  intro s t i hi held g obs
  let get := word (publish p n) s
  have l : Seen p n i g s get := fun _ _ => rfl
  have r : Seen p n i g t get := by
    intro j need
    have e := required.mp need
    exact keep _ e.1 e.2.1 _ _ _ _ (obs j need)
  constructor
  · rw [← score p hi l,← score p hi r,held.2]
  intro j le req
  rw [← correct p hi l le req,← correct p hi r le req,held.1,held.2]

/-- Test just the terminal checkpoint, or one interior contribution
from an independent observer. Three links suffice to separate the tests. -/
theorem necessary (size : 3 ≤ n) (fin : FiniteWords X) (hh : Full n h)
    (safe : Silent n d f h) : Refines n d f h := by
  intro k lo hi a b x y eq
  by_cases last : k = n
  · subst k
    let s : World X := fun j => if j = n then b else a
    let t : World X := fun j => if j = n then y else if j = n-1 then x else a
    have r : Pair 0 s t := by
      simp [Pair,s,t,show 0 ≠ n by omega,show 0 ≠ n-1 by omega]
    have e := safe s t 0 (by omega) r (fun _ => false) (by
      intro j need
      have jn : j = n := by simpa [required] using (required.mp need).2.2.2
      subst j
      simpa [word,s,t,show n-1 ≠ n by omega] using eq)
    simpa [s,t] using e.1
  simp only [ite_eq_right last]
  by_cases first : k = 1
  · subst k
    let s : World X := fun j => if j = 0 then a else if j = 1 then b else x
    let t : World X := fun j => if j = 1 then y else x
    have r : Pair n s t := by
      simp [Pair,s,t,show n-1 ≠ 0 by omega,show n-1 ≠ 1 by omega,
        show n ≠ 1 by omega,show n ≠ 0 by omega]
    have e := safe s t n (by omega) r (fun j => j == 1) (by
      intro j need
      have j1 : j = 1 := by
        simp only [required,beq_iff_eq] at need
        omega
      subst j
      exact eq)
    exact e.2 1 (by omega) (by decide)
  let s : World X := fun j => if j = k then b else a
  let t : World X := fun j => if j = k then y else if j = k-1 then x else a
  obtain ⟨z,u⟩ := fin _ (forward fin hh (show 0 < n by omega) (Nat.le_refl n)
      (t (n-1))) (word f s n)
  let v : World X := fun j => if j = n then z else t j
  have r : Pair 0 s v := by
    simp [Pair,s,v,t,show 0 ≠ k by omega,show 0 ≠ n by omega,show 0 ≠ k-1 by omega]
  have e := safe s v 0 (by omega) r (fun j => j == k) (by
    intro j need
    have cases : j = n ∨ j = k := by
      simp only [required,beq_iff_eq] at need
      omega
    rcases cases with rfl|rfl
    · simpa [word,v,show j-1 ≠ j by omega] using u.symm
    · simpa [word,s,v,t,last,show j-1 ≠ j by omega,show j-1 ≠ n by omega] using eq)
  simpa [Value,word,s,v,t,last,show k-1 ≠ k by omega,show k-1 ≠ n by omega,
    show k ≠ 0 by omega] using e.2 k hi (by simp)

theorem criterion (p : Steps X) (size : 3 ≤ n) (fin : FiniteWords X) (hh : Full n h) :
    Silent n p.delta f h ↔ Refines n p.delta f h :=
  ⟨necessary size fin hh,sufficient p⟩

/-- There is exactly one untagged interpretation at full utilization.
The argument includes changes at a single arbitrary cell. -/
theorem rigid (p : Steps X) (size : 3 ≤ n) (fin : FiniteWords X) (hh : Full n h)
    (safe : Silent n p.delta f h) :
    ∀ k, 0 < k → k ≤ n → ∀ a b, f k a b = h k a b := by
  intro k lo hi a b
  obtain ⟨y,e⟩ := fin _ (forward fin hh lo hi a) (f k a b)
  have q := necessary size fin hh safe k lo hi a b a y e.symm
  have r : b = y := by
    split at q
    · exact q
    exact (difference p).after _ _ q
  exact e.symm.trans (congrArg (h k a) r.symm)

/-- A selected decoder can vary by cell. Its local obligation is
enough to recover the entire input of the compiled reader. -/
def Realizes (n : Nat) (f : Board X) (decodeAt : Nat → X → X) (p : Steps X) :=
  ∀ k, 0 < k → k ≤ n → ∀ a b, decodeAt k (f k a b) = publish p n k a b

/-- A board permitting the lowest probe sets in every context is
a symbol-by-symbol renaming of the direct representation. -/
theorem normal (p : Steps X) (size : 3 ≤ n) (fin : FiniteWords X) (hf : Full n f)
    (base : X) : Silent n p.delta f f ↔ ∃ r, Realizes n f r p := by
  constructor
  · intro ok
    have ext := necessary size fin hf ok
    classical
    let inv := fun k y => if h : ∃ x, f k base x = y then Classical.choose h else base
    refine ⟨fun k y => publish p n k base (inv k y),?_⟩
    intro k lo hi a b
    have e := fin _ (forward fin hf lo hi base) (f k a b)
    apply ext k lo hi
    unfold inv
    rw [dite_eq_left e]
    exact Classical.choose_spec e
  rintro ⟨r,h⟩
  apply sufficient
  intro k lo hi a b x y eq
  exact (h k lo hi a b).symm.trans ((congrArg (r k) eq).trans (h k lo hi x y))

theorem mixed {r u : Nat → X → X} {p : Steps X}
    (old : Realizes n f r p) (new : Realizes n h u p) (pick : Nat → Bool) :
    Realizes n (fun k => if pick k then h k else f k)
      (fun k => if pick k then u k else r k) p := by
  intro k lo hi a b
  cases e : pick k
  · simpa [e] using old k lo hi a b
  simpa [e] using new k lo hi a b

theorem runMixed {r : Nat → X → X} {p : Steps X} {i : Nat}
    (ok : Realizes n f r p) (hi : i ≤ n) (q : Ask X) (s : World X) :
    let a := build p n i q (s (i-1)) (s i)
    run (fun k => r k (word f s k)) a = run (word (publish p n) s) a := by
  dsimp only
  symm
  apply replay
  intro j m
  have w := (implements p hi q s).1 j m
  exact (ok j w.1 w.2 _ _).symm

end Koto.KeelSwitch
