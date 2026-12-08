import Std

/-! Mathematical contracts for three concrete protocol operations.
    The correspondence record identifies the Go functions and host assumptions. -/
namespace Koto.Protocol

namespace HTTP2

inductive Status where
  | ok | invalid | exhausted | overflow
  deriving DecidableEq, Repr

/-- The Go methods return a status and leave the receiver at the given size. -/
def consume (w n : Int32) : Status × Int32 :=
  if n < 0 then (.invalid, w)
  else if w < n ∧ n ≠ 0 then (.exhausted, w)
  else (.ok, w - n)

def update (w n : Int32) : Status × Int32 :=
  if n ≤ 0 then (.invalid, w)
  else
    let sum := w.toInt64 + n.toInt64
    if sum > 2147483647 then (.overflow, w)
    else (.ok, sum.toInt32)

inductive Debit (w n : Int) : Status → Int → Prop where
  | invalid : n < 0 → Debit w n .invalid w
  | empty : n = 0 → Debit w n .ok w
  | exhausted : 0 < n → w < n → Debit w n .exhausted w
  | ok : 0 < n → n ≤ w → Debit w n .ok (w - n)

theorem debit_ok_iff : Debit w n .ok out ↔
    0 ≤ n ∧ (n = 0 ∨ n ≤ w) ∧ out = w - n := by
  constructor
  · intro h
    cases h <;> omega
  · rintro ⟨_, credit, rfl⟩
    by_cases z : n = 0
    · subst n
      simpa using (Debit.empty (w := w) rfl)
    · exact .ok (by omega) (credit.resolve_left z)

/-- Splitting a nonnegative payload preserves successful debit and its final
    window, including empty chunks when the stream has negative credit. -/
theorem debit_split (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ mid, Debit w a .ok mid ∧ Debit mid b .ok out) ↔ Debit w (a + b) .ok out := by
  simp only [debit_ok_iff]
  constructor
  · rintro ⟨mid, left, right⟩
    omega
  · intro whole
    exact ⟨w - a, by omega⟩

inductive Credit (w n : Int) : Status → Int → Prop where
  | invalid : n ≤ 0 → Credit w n .invalid w
  | overflow : 0 < n → 2147483647 < w + n → Credit w n .overflow w
  | ok : 0 < n → w + n ≤ 2147483647 → Credit w n .ok (w + n)

theorem Debit.functional (first : Debit w n a u) (second : Debit w n b v) : a = b ∧ u = v := by
  cases first <;> cases second <;> first | exact ⟨rfl,rfl⟩ | omega

theorem consume_refines (w n : Int32) :
    Debit w.toInt n.toInt (consume w n).1 (consume w n).2.toInt := by
  by_cases z : n = 0
  · subst n
    simpa [consume] using (Debit.empty (w := w.toInt) rfl)
  have nz : n.toInt ≠ 0 := by
    intro eq
    apply z
    exact Int32.toInt_inj.mp (by simpa using eq)
  unfold consume
  split <;> rename_i h
  · exact .invalid (Int32.lt_iff_toInt_lt.mp h)
  · have hn := Int32.not_lt.mp h
    have nonnegative : 0 ≤ n.toInt := by simpa using (Int32.le_iff_toInt_le.mp hn)
    have positive : 0 < n.toInt := by omega
    split <;> rename_i hw
    · exact .exhausted positive (Int32.lt_iff_toInt_lt.mp hw.1)
    · have hle := Int32.not_lt.mp (fun lt => hw ⟨lt,z⟩)
      simp only [Int32.toInt_sub_of_le w n hn hle]
      exact .ok positive (Int32.le_iff_toInt_le.mp hle)

theorem consume_exact (w n : Int32) (status : Status) (remaining : Int) :
    Debit w.toInt n.toInt status remaining ↔
      (consume w n).1 = status ∧ (consume w n).2.toInt = remaining := by
  refine ⟨(consume_refines w n).functional, ?_⟩
  rintro ⟨rfl,rfl⟩
  exact consume_refines w n

theorem update_refines (w n : Int32) :
    Credit w.toInt n.toInt (update w n).1 (update w n).2.toInt := by
  have wl := w.le_toInt
  have wu := w.toInt_lt
  have nl := n.le_toInt
  have nu := n.toInt_lt
  have wide : (w.toInt64 + n.toInt64).toInt = w.toInt + n.toInt := by
    rw [Int64.toInt_add, Int32.toInt_toInt64, Int32.toInt_toInt64]
    apply Int.bmod_eq_of_le <;> omega
  unfold update
  split <;> rename_i h
  · exact .invalid (Int32.le_iff_toInt_le.mp h)
  · have hn : 0 < n.toInt := Int32.lt_iff_toInt_lt.mp (Int32.not_le.mp h)
    dsimp only
    split <;> rename_i hw
    · have := Int64.lt_iff_toInt_lt.mp hw
      rw [wide] at this
      exact .overflow hn this
    · have hb := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp hw)
      rw [wide] at hb
      change w.toInt + n.toInt ≤ 2147483647 at hb
      simp only [Int64.toInt_toInt32, wide]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      exact .ok hn hb

end HTTP2

namespace WebSocket

abbrev Key := Fin 4 → BitVec 8

theorem key_index (i : Nat) : i &&& 3 = i % 4 :=
  Nat.and_two_pow_sub_one_eq_mod i 2

/-- The key is a value copy. The offset counts bytes from the frame start. -/
def mask (key : Key) (offset : Nat) : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | b :: bs =>
    let slot : Fin 4 := ⟨offset &&& 3, by rw [key_index]; omega⟩
    (b ^^^ key slot) :: mask key (offset + 1) bs

theorem mask_cons (k : Key) (i : Nat) (b : BitVec 8) (bs : List (BitVec 8)) :
    mask k i (b :: bs) = (b ^^^ k ⟨i % 4, by omega⟩) :: mask k (i + 1) bs := by
  simp [mask, key_index]

theorem mask_involution (k : Key) (i : Nat) (bs : List (BitVec 8)) :
    mask k i (mask k i bs) = bs := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp [mask_cons, ih, BitVec.xor_assoc]

theorem mask_append (k : Key) (i : Nat) (a b : List (BitVec 8)) :
    mask k i (a ++ b) = mask k i a ++ mask k (i + a.length) b := by
  induction a generalizing i with
  | nil => simp [mask]
  | cons x xs ih => simp [mask_cons, ih, Nat.add_assoc, Nat.add_comm 1]

end WebSocket

namespace QUIC

inductive Width where
  | one | two | four | eight
  deriving DecidableEq, Repr

def Width.bytes : Width → Nat
  | .one => 1 | .two => 2 | .four => 4 | .eight => 8

def Width.fits (w : Width) (value : Nat) : Prop := value < 2 ^ (8 * w.bytes - 2)

/-- The signed Go sentinel -1 is represented by none. -/
def choose (value : Nat) : Option Width :=
  if value ≤ 63 then some .one
  else if value ≤ 16383 then some .two
  else if value ≤ 1073741823 then some .four
  else if value ≤ 4611686018427387903 then some .eight
  else none

private theorem allWidths {p : Width → Prop} :
    (∀ w, p w) ↔ p .one ∧ p .two ∧ p .four ∧ p .eight :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨a,b,c,d⟩ w => by cases w <;> assumption⟩

theorem choose_least (n : Nat) (w : Width) :
    choose n = some w ↔ w.fits n ∧ ∀ v : Width, v.fits n → w.bytes ≤ v.bytes := by
  unfold choose
  split <;> repeat' split
  all_goals cases w <;> simp_all [allWidths, Width.fits, Width.bytes] <;> omega

theorem choose_none (n : Nat) : choose n = none ↔ 2 ^ 62 ≤ n := by
  unfold choose
  split <;> repeat' first | split | (solve | simp_all | omega | simp_all <;> omega)

end QUIC
end Koto.Protocol
