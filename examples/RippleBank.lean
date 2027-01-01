import RippleClock

/-! Online allocation in increasing order of right endpoints. A bank
entry holds the successor of the last wave that used that address,
with zero meaning unused. Pick the latest compatible use, breaking
ties toward the smallest address. -/
namespace Koto.RippleBank
open RippleClock

def scan (endAt : Nat → Nat) (l : Nat) : Nat → Nat → Nat
  | 0,b => b
  | n+1,b => scan endAt l n (if endAt n ≤ l ∧ endAt b ≤ endAt n then n else b)

def Prefer (f : Nat → Nat) (a b : Nat) :=
  f b ≤ f a ∧ (f a = f b → a ≤ b)

theorem better {f a b c} (x : Prefer f a b) (y : Prefer f b c) : Prefer f a c := by
  unfold Prefer at *
  omega

theorem scanSpec (f : Nat → Nat) (l n b : Nat) (upper : n ≤ b) (ok : f b ≤ l) :
    let a := scan f l n b
    a ≤ b ∧ f a ≤ l ∧ Prefer f a b ∧ ∀ j < n, f j ≤ l → Prefer f a j := by
  induction n generalizing b with
  | zero => exact ⟨Nat.le_refl _,ok,⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩,by simp⟩
  | succ n ih =>
    rw [scan]
    split
    next h =>
      obtain ⟨small,free,win,rest⟩ := ih n (Nat.le_refl _) h.1
      refine ⟨by omega,free,better win ⟨h.2,fun _ => by omega⟩,?_⟩
      intro j lt mem
      by_cases eq : j = n
      · exact eq ▸ win
      exact rest j (by omega) mem
    next h =>
      obtain ⟨small,free,win,rest⟩ := ih b (by omega) ok
      refine ⟨small,free,win,?_⟩
      intro j lt mem
      by_cases eq : j = n
      · subst j
        exact better win (by unfold Prefer; omega)
      exact rest j (by omega) mem

variable (lo : Nat → Nat)

def stamp : Nat → (Nat → Nat)
  | 0 => fun _ => 0
  | n+1 =>
    let f := stamp n
    let a := scan f (lo n) n n
    fun i => if i = a then n+1 else f i

def pick (n : Nat) := scan (stamp lo n) (lo n) n n

theorem update (n j : Nat) :
    stamp lo (n+1) j = if j = pick lo n then n+1 else stamp lo n j := rfl

theorem fresh (n : Nat) : ∀ j ≥ n, stamp lo n j = 0 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    have a : pick lo n ≤ n :=
      (scanSpec (stamp lo n) (lo n) n n (Nat.le_refl _) (by rw [ih n (Nat.le_refl _)]; omega)).1
    intro j h
    rw [update,ite_eq_right (by omega),ih j (by omega)]

theorem chosen (n : Nat) :
    let a := pick lo n
    a ≤ n ∧ stamp lo n a ≤ lo n ∧
      ∀ j ≤ n, stamp lo n j ≤ lo n → Prefer (stamp lo n) a j := by
  obtain ⟨small,ok,win,rest⟩ := scanSpec (stamp lo n) (lo n) n n (Nat.le_refl _)
    (by rw [fresh lo _ _ (Nat.le_refl _)]; omega)
  refine ⟨small,ok,fun j h good => ?_⟩
  by_cases eq : j = n
  · subst j; exact win
  exact rest _ (by omega) good

theorem stays (n j : Nat) : stamp lo n j ≤ stamp lo (n+1) j := by
  have lim (m) : stamp lo m j ≤ m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => rw [update]; split <;> omega
  rw [update]
  split
  · exact Nat.le_succ_of_le (lim _)
  exact Nat.le_refl _

theorem past {i n : Nat} (h : i < n) : i < stamp lo n (pick lo i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i; simp [update]
    exact Nat.lt_of_lt_of_le (ih (by omega)) (stays _ _ _)

theorem separates (n : Nat) : Separate lo n (pick lo) := by
  intro i j lt _ h eq
  have newer := past lo lt
  rw [eq] at newer
  have := (chosen lo j).2.1
  omega

/-- The nonzero part of the table is always a compact prefix. -/
theorem packed (n : Nat) : ∀ i j, i < j → 0 < stamp lo n j → 0 < stamp lo n i := by
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ n ih =>
    intro i j lt live
    apply Nat.lt_of_lt_of_le _ (stays _ _ _)
    by_cases eq : j = pick lo n
    · subst j
      by_cases h : 0 < stamp lo n (pick lo n)
      · exact ih _ _ lt h
      obtain ⟨a,_,best⟩ := chosen lo n
      by_cases z : stamp lo n i = 0
      · have e := (best i (by omega) (by omega)).2 (by omega)
        omega
      omega
    rw [update,ite_eq_right eq] at live
    exact ih _ _ lt live

end Koto.RippleBank
