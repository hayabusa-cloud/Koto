import PennonGroups

namespace Koto.Pennon.Groups
open Braid
variable {n k b t : Nat}

abbrev Pairs (n : Nat) := fun _ : Fin n => Bool

theorem digits (xs : List (Fin n)) (nd : xs.Nodup) (f : Nat → Bool) :
    ∃ v : Fin n → Bool, ∀ j (h : j < xs.length), v xs[j] = f j := by
  induction xs generalizing f with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨v,r⟩ := ih tail (fun i => f (i+1))
    refine ⟨fun i => if i = a then f 0 else v i,?_⟩
    intro j h
    cases j with
    | zero => simp
    | succ j =>
      have l : j < xs.length := Nat.lt_of_succ_lt_succ h
      have ne : xs[j] ≠ a := fun e => fresh (e ▸ List.getElem_mem l)
      simp only [List.getElem_cons_succ,ite_eq_right ne,r j l]

/-- The selected groups of one key carry independently chosen bits. -/
theorem pressure (xs : List (Fin n)) (nd : xs.Nodup)
    (code : (Fin n → Bool) → Fin b)
    (recover : ∀ x y, code x = code y → ∀ i ∈ xs, x i = y i) :
    2 ^ xs.length ≤ b := by
  classical
  let vec (x : Fin (2 ^ xs.length)) := (digits xs nd x.val.testBit).choose
  let enc (x : Fin (2 ^ xs.length)) := code (vec x)
  have inj : Function.Injective enc := by
    intro x y e
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j < xs.length
    · exact ((digits xs nd x.val.testBit).choose_spec j h).symm.trans
        ((recover _ _ e _ (List.getElem_mem h)).trans
          ((digits xs nd y.val.testBit).choose_spec j h))
    have high := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt h)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt high)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt high)).symm
  have distinct : ((List.finRange (2 ^ xs.length)).map enc).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun r e => r (inj e))
  have sub : (List.finRange (2 ^ xs.length)).map enc ⊆ List.finRange b :=
    fun _ _ => List.mem_finRange _
  simpa using distinct.length_le_of_subset sub

theorem lower (nz : b ≠ 0) (g : Packing (Pairs n) (Fin k) (Fin b)) :
    n ≤ k * b.log2 := by
  obtain ⟨slot,code,read⟩ := g
  let cell (j : Fin k) := (List.finRange n).filter fun i => decide (slot i = j)
  have each (j : Fin k) : (cell j).length ≤ b.log2 := by
    apply (Nat.le_log2 nz).mpr
    apply pressure _ ((List.nodup_finRange n).sublist List.filter_sublist) (code j)
    exact fun x y e i h => read j x y e i (of_decide_eq_true (List.mem_filter.mp h).2)
  have sum (js : List (Fin k)) : (js.flatMap cell).length ≤ js.length * b.log2 := by
    induction js with
    | nil => simp
    | cons a js ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add ih (each a)
  have sub : List.finRange n ⊆ (List.finRange k).flatMap cell :=
    fun i h => List.mem_flatMap.mpr ⟨slot i,List.mem_finRange _,
      List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩⟩
  simpa using Nat.le_trans ((List.nodup_finRange n).length_le_of_subset sub) (sum (List.finRange k))

def number : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | t+1, f => 2 * number t (fun i => f (i+1)) + (if f 0 then 1 else 0)

theorem fits (f : Nat → Bool) : number t f < 2 ^ t := by
  induction t generalizing f with
  | zero => simp [number]
  | succ t ih =>
    rw [number,Nat.pow_succ]
    have := ih (fun i => f (i+1))
    split <;> omega

theorem readBit (f : Nat → Bool) {j} (h : j < t) :
    (number t f).testBit j = f j := by
  induction t generalizing f j with
  | zero => contradiction
  | succ t ih =>
    rw [number]
    cases j with
    | zero => rw [Nat.testBit_zero,Nat.mul_add_mod]; cases f 0 <;> decide
    | succ j =>
      rw [Nat.testBit_succ,Nat.mul_add_div (by decide : 2 > 0)]
      have z : (if f 0 then 1 else 0) / 2 = 0 := by split <;> decide
      rw [z,Nat.add_zero]
      exact ih (fun i => f (i+1)) (Nat.lt_of_succ_lt_succ h)

theorem upper (nz : b ≠ 0) (bound : n ≤ k * b.log2) :
    Packing (Pairs n) (Fin k) (Fin b) := by
  let t := b.log2
  have size (i : Fin n) : i.val < t * k := by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le i.isLt bound
  let slot (i : Fin n) : Fin k := ⟨i.val / t,Nat.div_lt_of_lt_mul (size i)⟩
  let bits (j : Fin k) (x : Tuple (Pairs n)) (r : Nat) :=
    if h : t*j.val+r < n then x ⟨_,h⟩ else false
  let code (j : Fin k) (x : Tuple (Pairs n)) : Fin b :=
    ⟨number t (bits j x),Nat.lt_of_lt_of_le (fits _) (Nat.log2_self_le nz)⟩
  refine ⟨slot,code,?_⟩
  intro j x y e i same
  subst j
  have pos : 0 < t := Nat.pos_of_ne_zero fun z => by simpa [z] using size i
  have h := Nat.mod_lt i.val pos
  have eq := congrArg (fun a : Fin b => a.val.testBit (i.val % t)) e
  change (number t (bits (slot i) x)).testBit _ = (number t (bits (slot i) y)).testBit _ at eq
  rw [readBit _ h,readBit _ h] at eq
  have pick (z : Tuple (Pairs n)) : bits (slot i) z (i.val % t) = z i := by
    dsimp [bits,slot]
    split
    · exact congrArg z (Fin.ext (Nat.div_add_mod i.val t))
    · rename_i no
      exact (no (by rw [Nat.div_add_mod]; exact i.isLt)).elim
  exact (pick x).symm.trans (eq.trans (pick y))

def allPairs (n : Nat) : Cover (Sigma (Pairs n)) :=
  ⟨(List.finRange n).flatMap fun i => [⟨i,false⟩,⟨i,true⟩],by
    rintro ⟨i,v⟩
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩
    cases v <;> simp⟩

/-- Exactly floor(log₂ b) independent binary choices fit in a key.
Neither side assumes that a direct law treats the groups separately. -/
theorem capacity (nz : b ≠ 0) :
    (∃ d : Law (Port (Pairs n)) (Fin k) (Fin b), Same (direct d) (gate (Pairs n))) ↔
      n ≤ k * b.log2 := by
  have : Nonempty (Fin b) := ⟨⟨0,Nat.pos_of_ne_zero nz⟩⟩
  exact (product (allPairs n)).trans ⟨lower nz,upper nz⟩

end Koto.Pennon.Groups
