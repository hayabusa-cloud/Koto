import Std

/-! Mathematical contracts for selected protocol operations.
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

/-- The first byte declares the wire width, including any leading zeroes in the payload. -/
def wireBytes (head : UInt8) : Nat := 2 ^ (head.toNat / 64)

theorem wireBytes_cases (head : UInt8) :
    wireBytes head = 1 ∨ wireBytes head = 2 ∨ wireBytes head = 4 ∨ wireBytes head = 8 := by
  have bound := head.toNat_lt
  have tags : head.toNat / 64 = 0 ∨ head.toNat / 64 = 1 ∨
      head.toNat / 64 = 2 ∨ head.toNat / 64 = 3 := by omega
  rcases tags with h | h | h | h <;> simp [wireBytes, h]

theorem wireBytes_shift (head : UInt8) : 1 <<< (head.toNat >>> 6) = wireBytes head := by
  simp [wireBytes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

def bigEndian (bytes : List UInt8) : Nat :=
  bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- Read the declared field in network order and discard its two width bits. -/
def consume : List UInt8 → Nat × Nat
  | [] => (0, 0)
  | head :: tail =>
    let n := wireBytes head
    if (head :: tail).length < n then (0, 0)
    else (bigEndian ((head :: tail).take n) % 2 ^ (8 * n - 2), n)

theorem consume_incomplete (head : UInt8) (tail : List UInt8) :
    (consume (head :: tail)).2 = 0 ↔ (head :: tail).length < wireBytes head := by
  have positive : 0 < wireBytes head := Nat.two_pow_pos _
  simp only [consume]
  split <;> simp_all <;> omega

/-- A complete field consumes exactly its declared span and leaves any suffix for the caller. -/
theorem consume_field (head : UInt8) (payload suffix : List UInt8)
    (span : (head :: payload).length = wireBytes head) :
    consume ((head :: payload) ++ suffix) =
      (bigEndian (head :: payload) % 2 ^ (8 * wireBytes head - 2), wireBytes head) := by
  have enough : ¬ ((head :: payload) ++ suffix).length < wireBytes head := by
    rw [List.length_append, span]
    omega
  change (if ((head :: payload) ++ suffix).length < wireBytes head then _ else _) = _
  rw [ite_eq_right enough]
  exact congrArg (fun bs => (bigEndian bs % 2 ^ (8 * wireBytes head - 2), wireBytes head))
    (List.take_left' span)

theorem consume_span_le (input : List UInt8) : (consume input).2 ≤ input.length := by
  cases input with
  | nil => decide
  | cons head tail => simp only [consume]; split <;> simp_all

/-- A slice of the original input, described relative to its first byte. -/
structure ByteBorrow where
  offset : Nat
  size : Nat
  capacity : Nat
  deriving DecidableEq, Repr

/-- A missing field returns nil and zero. A complete field borrows only its payload. -/
def borrowBytes (input : List UInt8) : Option ByteBorrow × Nat :=
  let (size, width) := consume input
  if 0 < width ∧ width + size ≤ input.length then
    (some ⟨width, size, size⟩, width + size)
  else (none, 0)

/-- A complete length prefix and its payload determine the borrow for every following suffix. -/
theorem borrowBytes_complete (head : UInt8) (digits payload suffix : List UInt8)
    (span : (head :: digits).length = wireBytes head)
    (size : bigEndian (head :: digits) % 2 ^ (8 * wireBytes head - 2) = payload.length) :
    borrowBytes ((head :: digits) ++ (payload ++ suffix)) =
      (some ⟨(head :: digits).length, payload.length, payload.length⟩,
       (head :: digits).length + payload.length) := by
  rw [borrowBytes, consume_field head digits (payload ++ suffix) span, size, ← span]
  simp [Nat.add_assoc]
  omega

theorem borrowBytes_incomplete (input : List UInt8) :
    borrowBytes input = (none, 0) ↔
      (consume input).2 = 0 ∨ input.length < (consume input).2 + (consume input).1 := by
  unfold borrowBytes
  cases consume input with
  | mk size width => dsimp only; split <;> simp_all <;> omega

/-- The remaining input bounds both the Go int conversion and the addition on success. -/
theorem borrowBytes_int_bounds (input : List UInt8) (intMax : Nat) (fit : input.length ≤ intMax)
    (available : (consume input).1 ≤ input.length - (consume input).2) :
    (consume input).1 ≤ intMax ∧ (consume input).2 + (consume input).1 ≤ intMax := by
  have := consume_span_le input
  omega

/-- The slice ends at the next field even if the original input has additional capacity. -/
theorem borrowBytes_partition {input : List UInt8} {view : ByteBorrow} {used : Nat}
    (read : borrowBytes input = (some view, used)) :
    view.capacity = view.size ∧ view.offset + view.size = used ∧ 0 < used ∧ used ≤ input.length ∧
      input.take view.offset ++ ((input.drop view.offset).take view.size ++ input.drop used) = input := by
  simp only [borrowBytes] at read
  split at read
  · rename_i fits
    simp only [Prod.mk.injEq, Option.some.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    refine ⟨rfl, rfl, by omega, fits.2, ?_⟩
    dsimp only
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · simp at read

/-- Reading from the remaining input keeps both borrowed ranges disjoint, even after reslicing. -/
theorem borrowBytes_consecutive {input : List UInt8} {left right : ByteBorrow} {used spent : Nat}
    (first : borrowBytes input = (some left, used))
    (second : borrowBytes (input.drop used) = (some right, spent)) :
    left.offset + left.capacity ≤ used + right.offset ∧
      used + right.offset + right.capacity = used + spent ∧ used + spent ≤ input.length := by
  obtain ⟨leftCap, leftEnd, _, leftBound, _⟩ := borrowBytes_partition first
  obtain ⟨rightCap, rightEnd, _, rightBound, _⟩ := borrowBytes_partition second
  simp only [List.length_drop] at rightBound
  omega

end QUIC
end Koto.Protocol
