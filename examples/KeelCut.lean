import KeelCode

/-! A missing read has a pointwise witness. Alter one side of the
cut while preserving the local receipt and every other posted word. -/
namespace Koto.KeelCut
open KeelCode

variable {X : Type} {n i k : Nat} {f : Board X} {s t : World X}

def Other (n k : Nat) (f : Board X) (s t : World X) :=
  ∀ j, 0 < j → j ≤ n → j ≠ k → word f s j = word f t j

def Varies (X : Type) := ∀ x : X, ∃ y, x ≠ y

theorem leftCut (fin : FiniteWords X) (alt : Varies X) (law : Law n f)
    (lo : 0 < k) (hi : k < i) (endAt : i ≤ n) (s : World X) :
    ∃ t, Pair i s t ∧ Other n k f s t ∧ (∀ j, k ≤ j → s j = t j) ∧ s (k-1) ≠ t (k-1) := by
  obtain ⟨x,d⟩ := alt (s (k-1))
  let u := fun l => if l = k-1 then x else s l
  obtain ⟨t,h,p⟩ := fillLeft (f:=f) s u (k-1) fun j a b y =>
    fin _ (law.prev j a (by omega) y)
  have z : ∀ j, k ≤ j → s j = t j := by
    intro j q
    rw [h j (by omega)]
    simp [u,show j ≠ k-1 by omega]
  refine ⟨t,⟨z _ (by omega),z _ (by omega)⟩,?_,z,?_⟩
  · intro j a _ ne
    by_cases lt : j < k
    · exact p j a (by omega)
    simp only [word,z j (by omega),z (j-1) (by omega)]
  · simpa [h (k-1) (by omega),u] using d

theorem rightCut (fin : FiniteWords X) (alt : Varies X) (law : Law n f)
    (lo : i < k) (s : World X) :
    ∃ t, Pair i s t ∧ Other n k f s t ∧ (∀ j, j < k → s j = t j) ∧ s k ≠ t k := by
  obtain ⟨x,d⟩ := alt (s k)
  let u := fun l => if l = k then x else s l
  obtain ⟨t,h,p⟩ := fillRight (f:=f) s u k n fun j a b y =>
    fin _ (law.next j (by omega) b y)
  have z : ∀ j, j < k → s j = t j := by
    intro j q
    rw [h j (by omega)]
    simp [u,show j ≠ k by omega]
  refine ⟨t,⟨z _ (by omega),z _ lo⟩,?_,z,?_⟩
  · intro j _ b ne
    by_cases lt : k < j
    · exact p j lt b
    simp only [word,z j (by omega),z (j-1) (by omega)]
  · simpa [h k (by omega),u] using d

abbrev Goal := Nat → Bool

/-- Read the total and just the requested contributions. The first
contribution is the initial checkpoint relative to a known baseline. -/
def Value (d : Board X) (s : World X) (j : Nat) := if j = 0 then s 0 else word d s j
def Agrees (n : Nat) (d : Board X) (g : Goal) (s t : World X) :=
  s n = t n ∧ ∀ j, j ≤ n → g j → Value d s j = Value d t j

def needs (n i : Nat) (g : Goal) (k : Nat) : Bool :=
  0 < k && k ≤ n && k != i &&
    (k == n || g k || (k < i && g 0) || (i < k && g n))

theorem required {g : Goal} : needs n i g k ↔
    0 < k ∧ k ≤ n ∧ k ≠ i ∧ (k = n ∨ g k ∨ (k < i ∧ g 0) ∨ (i < k ∧ g n)) := by
  simp only [needs,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne]
  simp [and_assoc,or_assoc]

variable {d : Board X} {g : Goal}

/-- Contribution labels determine either endpoint from the other. -/
structure Difference (d : Board X) : Prop where
  after : ∀ k a, One (d k a)
  before : ∀ k b, One (fun a => d k a b)

theorem force (fin : FiniteWords X) (alt : Varies X) (full : Full n f)
    (diff : Difference d) (hi : i ≤ n) (s : World X) (need : needs n i g k) :
    ∃ t, Pair i s t ∧ Other n k f s t ∧ ¬ Agrees n d g s t := by
  obtain ⟨lo,hk,ne,why⟩ := required.mp need
  have law := (classify fin).mp full
  by_cases e : k < i
  · obtain ⟨t,a,b,z,v⟩ := leftCut fin alt law lo e hi s
    refine ⟨t,a,b,?_⟩
    rintro ⟨_,yes⟩
    rcases why with bad|own|start|bad
    · omega
    · have p := yes k hk own
      simp only [Value,ite_eq_right (show k ≠ 0 by omega),word,z k (by omega)] at p
      exact v (diff.before _ _ p)
    · have p : s 0 = t 0 := by simpa [Value] using yes 0 (by omega) start.2
      apply v
      suffices ∀ j, j < k → s j = t j from this _ (by omega)
      intro j
      induction j with
      | zero => exact fun _ => p
      | succ j ih =>
        intro h
        have u := b (j+1) (by omega) (by omega) (by omega)
        simp only [word,Nat.add_sub_cancel,ih (by omega)] at u
        exact law.next _ (by omega) (by omega) _ u
    · have := bad.1; omega
  obtain ⟨t,a,b,z,v⟩ := rightCut fin alt law (show i < k by omega) s
  refine ⟨t,a,b,?_⟩
  rintro ⟨last,yes⟩
  rcases why with rfl|own|bad|stop
  · exact v last
  · have p := yes k hk own
    simp only [Value,ite_eq_right (show k ≠ 0 by omega),word,z (k-1) (by omega)] at p
    exact v (diff.after _ _ p)
  · exact e bad.1
  · by_cases kn : k = n
    · subst k; exact v last
    have p := yes n (by omega) stop.2
    simp only [Value,ite_eq_right (show n ≠ 0 by omega),word,last] at p
    have w : s (n-1) = t (n-1) := diff.before _ _ p
    apply v
    suffices ∀ j, k ≤ j → j < n → s j = t j from this _ (by omega) (by omega)
    intro j l r
    suffices ∀ q, j+q=n-1 → s j = t j from this (n-1-j) (by omega)
    intro q
    induction q generalizing j with
    | zero =>
      intro h
      rwa [show j = n-1 by omega]
    | succ q ih =>
      intro h
      have x := ih (j:=j+1) (by omega) (by omega) (by omega)
      have u := b (j+1) (by omega) (by omega) (by omega)
      simp only [word,Nat.add_sub_cancel,x] at u
      exact law.prev _ (by omega) (by omega) _ u

end Koto.KeelCut
