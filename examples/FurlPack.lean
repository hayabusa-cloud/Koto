import FurlBound

/-! The entire finite resource frontier. Group all results in blocks
of d, use the first block for ordinary values, swap this block with
the spare after every barrier. The receiver keeps one bit. -/
namespace Koto.FurlPack
open FurlBound FurlPhase

variable {a r k d : Nat}
structure Fits (a r k d : Nat) : Prop where
  ordinary : r ≤ d
  total : a ≤ k*d
  positive : 0 < r
  both : r < a

variable (f : Fits a r k d)
include f in
theorem nonempty : 0 < k ∧ 0 < d := by
  have p := f.positive
  have t := f.total
  have b := f.both
  by_cases e : k = 0
  · simp [e] at t
    omega
  exact ⟨by omega,Nat.lt_of_lt_of_le p f.ordinary⟩

def first (k : Nat) (b : Bool) : Fin (k+1) := if b then ⟨k,by omega⟩ else 0

def send (f : Fits a r k d) (b : Bool) (x : Fin a) : Fin (k+1) × Fin d :=
  have u := nonempty f
  have l := (Nat.div_lt_iff_lt_mul u.2).mpr (Nat.lt_of_lt_of_le x.isLt f.total)
  (if x.val / d = 0 then first k b else ⟨x.val / d,by omega⟩,⟨x.val % d,Nat.mod_lt _ u.2⟩)

def unpack (q : Fin (k+1) × Fin d) : Nat :=
  d * (if q.1.val = k then 0 else q.1.val) + q.2.val

theorem inverse (b) (x) : unpack (send f b x) = x.val := by
  have u := nonempty f
  have l := (Nat.div_lt_iff_lt_mul u.2).mpr (Nat.lt_of_lt_of_le x.isLt f.total)
  unfold send unpack
  split
  · rename_i zero
    have m := Nat.div_add_mod x.val d
    rw [zero] at m
    cases b <;> simpa [first] using m
  simp only [ite_eq_right (Nat.ne_of_lt l)]
  exact Nat.div_add_mod _ _

def listen (k) (b : Bool) (p : Fin (k+1)) := p ≠ first k (!b)

theorem accepts (b) (x) : listen k b (send f b x).1 := by
  have u := nonempty f
  have l := (Nat.div_lt_iff_lt_mul u.2).mpr (Nat.lt_of_lt_of_le x.isLt f.total)
  unfold listen send
  split
  · cases b <;> simp [first,Fin.ext_iff] <;> omega
  rename_i ne
  intro eq
  have e := congrArg Fin.val eq
  cases b
  · exact Nat.ne_of_lt l e
  exact ne e

def build (f : Fits a r k d) : Code a (Fin (k+1)) (Fin d) where
  out h i := send f (phase (turns r h) i) (h i)
  wait h i := listen k (phase (turns r h) i)
  read _ _ := unpack

theorem causal (h t : Stream a) (i) (m : Same h t i) :
    phase (turns r h) i = phase (turns r t) i := by
  apply localPhase
  intro j l
  rw [turns,turns,m j l]

theorem valid : Valid r (build f) := by
  constructor
  · intro h t i m
    simp only [build,causal h t i (fun j l => m j (by omega)),m i (by omega)]
  · intro h t i m
    simp [build,causal _ _ _ m]
  · intro h
    apply FurlPhase.protect (turns r h) (first k) (listen k)
    · exact fun _ v => v rfl
    · intro i m
      have lt : (h i).val < r := by simpa [turns] using m
      simp only [build,send,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lt f.ordinary),ite_true]
    exact fun i => accepts f _ _
  exact fun h i => inverse f _ _

theorem frontier (pos : 0 < r) (more : r < a) :
    (∃ c : Code a (Fin (k+1)) (Fin d), Valid r c) ↔ r ≤ d ∧ a ≤ k*d :=
  ⟨fun ⟨_,v⟩ => ⟨width _ v pos (Nat.le_of_lt more),space _ v pos more⟩,
    fun h => ⟨_,valid ⟨h.1,h.2,pos,more⟩⟩⟩

end Koto.FurlPack
