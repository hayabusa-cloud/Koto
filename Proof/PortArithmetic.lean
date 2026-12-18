import Proof.PortStorage

/-! Eager evaluation of the arithmetic recovered from a direct Go port.
    Even an unselected arm must have defined loads and nonzero divisors. -/
namespace Koto.Port.Word

def eval32 (bank : List Nat) : Word → Option UInt32
  | .lit n => some (UInt32.ofNat n)
  | .input i => bank[i]?.map UInt32.ofNat
  | .offset n v => do return UInt32.ofNat n + (← v.eval32 bank)
  | .pair n x y => do return (← x.eval32 bank) * UInt32.ofNat n + (← y.eval32 bank)
  | .field n m v => do
    let x ← v.eval32 bank
    guard (0 < (UInt32.ofNat n).toNat ∧ 0 < (UInt32.ofNat m).toNat)
    return x / UInt32.ofNat n % UInt32.ofNat m
  | .payload n m v => do
    let x ← v.eval32 bank
    if UInt32.ofNat n ≤ x then
      guard (0 < (UInt32.ofNat m).toNat)
      return (x - UInt32.ofNat n) % UInt32.ofNat m
    else return 0
  | .choose n v a b => do
    let x ← v.eval32 bank
    let y ← a.eval32 bank
    let z ← b.eval32 bank
    return if x < UInt32.ofNat n then y else z

/-- Width bounds the result. A stride, payload base or test constant
    can be large even when the result has only one possible value. -/
def immediates : Word → Bool
  | .lit _ | .input _ => true
  | .offset _ v => v.immediates
  | .pair n x y => n < 2^32 && x.immediates && y.immediates
  | .field n _ v | .payload n _ v => n < 2^32 && v.immediates
  | .choose n v a b => n < 2^32 && v.immediates && a.immediates && b.immediates

theorem exact32 {r sizes bank : List Nat} {f : Nat → Nat} {w : Word}
    (len : r.length = sizes.length) (fit : Fits r sizes) (ok : w.valid sizes)
    (small : w.immediates)
    (cells : ∀ i ∈ w.inputs, i < r.length → bank[f i]? = r[i]?) :
    ∃ z, (w.rename f).eval32 bank = some z ∧ z.toNat = w.eval r := by
  have low {u : Word} (good : u.valid sizes) : u.eval r < 2^32 := by
    have h := u.bounded fit good
    rw [valid.eq_def] at good
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
    omega
  induction w with
  | lit n =>
    have bound := low ok
    simp only [eval] at bound
    simp [rename,eval32,eval,Nat.mod_eq_of_lt bound]
  | input i =>
    have bound := low ok
    rw [valid] at ok
    have pos : 0 < sizes[i]?.getD 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have hi : i < r.length := by
      rw [len]
      exact Nat.lt_of_not_ge fun h => by simp [List.getElem?_eq_none h] at pos
    simp only [eval,List.getElem?_eq_getElem hi,Option.getD_some] at bound
    simp [rename,eval32,eval,cells i (by simp [inputs]) hi,hi,Nat.mod_eq_of_lt bound]
  | offset n v ih =>
    have bound := low ok
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨x,hx,ex⟩ := ih ok.2 small cells
    simp only [eval] at bound
    have hn : n < 2^32 := by omega
    simp [rename,eval32,eval,hx,UInt32.toNat_add,ex,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt bound]
  | pair n a b ia ib =>
    have bound := low ok
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [immediates,Bool.and_eq_true,decide_eq_true_eq] at small
    have hn := small.1.1
    simp only [eval] at bound
    have mul : a.eval r * n < 2^32 := by omega
    obtain ⟨x,hx,ex⟩ := ia ok.2.1.2 small.1.2 (fun i hi => cells i (by simp [inputs,hi]))
    obtain ⟨y,hy,ey⟩ := ib ok.2.2 small.2 (fun i hi => cells i (by simp [inputs,hi]))
    simp [rename,eval32,eval,hx,hy,UInt32.toNat_add,UInt32.toNat_mul,ex,ey,
      Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt bound]
  | field n m v ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,width] at ok
    simp only [immediates,Bool.and_eq_true,decide_eq_true_eq] at small
    have hp := of_decide_eq_true ok.1.1
    have hm : m < 2^32 := Nat.lt_succ_of_le (of_decide_eq_true ok.1.2)
    obtain ⟨x,hx,ex⟩ := ih ok.2.2 small.2 cells
    simp [rename,eval32,eval,hx,ex,UInt32.toNat_mod,UInt32.toNat_div,
      Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt small.1,hp,ok.2.1,guard]
  | payload n m v ih =>
    simp only [valid,Bool.and_eq_true,width] at ok
    simp only [immediates,Bool.and_eq_true,decide_eq_true_eq] at small
    have hp := of_decide_eq_true ok.1.1
    have hm : m < 2^32 := Nat.lt_succ_of_le (of_decide_eq_true ok.1.2)
    obtain ⟨x,hx,ex⟩ := ih ok.2 small.2 cells
    by_cases le : UInt32.ofNat n ≤ x
    · simp [rename,eval32,eval,hx,ex,le,UInt32.toNat_mod,UInt32.toNat_sub_of_le _ _ le,
        Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt small.1,hp,guard]
    · have lt : v.eval r < n := by
        rwa [UInt32.le_iff_toNat_le,UInt32.toNat_ofNat',ex,Nat.mod_eq_of_lt small.1,Nat.not_le] at le
      simp [rename,eval32,eval,hx,le,Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]
  | choose n v a b iv ia ib =>
    simp only [valid,Bool.and_eq_true] at ok
    simp only [immediates,Bool.and_eq_true,decide_eq_true_eq] at small
    obtain ⟨x,hx,ex⟩ := iv ok.2.1.1 small.1.1.2 (fun i hi => cells i (by simp [inputs,hi]))
    obtain ⟨y,hy,ey⟩ := ia ok.2.1.2 small.1.2 (fun i hi => cells i (by simp [inputs,hi]))
    obtain ⟨z,hz,ez⟩ := ib ok.2.2 small.2 (fun i hi => cells i (by simp [inputs,hi]))
    simp [rename,eval32,eval,hx,hy,hz,UInt32.lt_iff_toNat_lt,Nat.mod_eq_of_lt small.1.1.1,
      apply_ite UInt32.toNat,ex,ey,ez]

end Koto.Port.Word
