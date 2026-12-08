import Proof.WebSocketResidual

/-! Compose the decoded frame admission and byte scan at an open text message.
    A failed admission or scan ends this completion attempt. -/
namespace Koto.Protocol.WebSocket.Text

structure Limits where
  maximum : UInt64
  assembling : Bool
  capacity : UInt64

def Limits.ceiling (c : Limits) : Nat :=
  if c.assembling then min c.maximum.toNat c.capacity.toNat else c.maximum.toNat

def reserve (c : Limits) (used size : UInt64) : Option UInt64 :=
  if size > c.maximum - used then none
  else
    let spent := used + size
    if c.assembling && spent > c.capacity then none else some spent

def Charges (c : Limits) (take : UInt64 → UInt64 → Option UInt64) : Prop :=
  ∀ used size, used.toNat ≤ c.ceiling →
    (take used size).map UInt64.toNat = if size.toNat ≤ c.ceiling - used.toNat
      then some (used.toNat + size.toNat) else none

theorem reserve_exact (c : Limits) : Charges c (reserve c) := by
  intro used size valid
  have lim : used.toNat ≤ c.maximum.toNat := by
    unfold Limits.ceiling at valid
    split at valid <;> omega
  have sub := UInt64.toNat_sub_of_le c.maximum used (UInt64.le_iff_toNat_le.mpr lim)
  unfold reserve
  by_cases fits : size > c.maximum - used
  · rw [ite_eq_left fits]
    have gt := UInt64.lt_iff_toNat_lt.mp fits
    rw [sub] at gt
    unfold Limits.ceiling
    split <;> (split <;> first | rfl | omega)
  · rw [ite_eq_right fits]
    have enough := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp fits)
    rw [sub] at enough
    have bound := c.maximum.toNat_lt
    have sum : (used+size).toNat = used.toNat+size.toNat := by
      rw [UInt64.toNat_add]
      apply Nat.mod_eq_of_lt
      omega
    cases mode : c.assembling <;>
      simp only [mode, Limits.ceiling, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ite_false, ite_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
        sum, Option.map_some] at valid ⊢
    all_goals repeat' first | split | (solve | rfl | omega | simp_all)

inductive Frame where
  | data (size : UInt64) (bytes : List Byte)
  | ping | pong

def Frame.valid : Frame → Prop
  | .data size bytes => size.toNat = bytes.length
  | .ping | .pong => True

def Frame.piece : Frame → Piece
  | .data _ bytes => .data bytes
  | .ping => .ping
  | .pong => .pong

def readFrames (take : UInt64 → UInt64 → Option UInt64) (next : Registers → Byte → Option Registers)
    (s : Registers) (used : UInt64) : List Frame → Option (Registers × UInt64)
  | [] => some (s,used)
  | .ping :: rest | .pong :: rest => readFrames take next s used rest
  | .data size bytes :: rest => do
    let consumed ← take used size
    let state ← Feed next s bytes
    readFrames take next state consumed rest

/-- Includes every intermediate frame cut, the residual grammar and exact
    remaining byte allowance. Failed frames have no subsequent delivery. -/
theorem frame_projection (c : Limits) (debit : Charges c take) (decode : Refines next)
    (atCut : s.normalize = q.registers) (valid : used.toNat ≤ c.ceiling)
    (wire : ∀ frame ∈ frames, Frame.valid frame) :
    (readFrames take next s used frames).map (fun p => (p.1.normalize, c.ceiling-p.2.toNat)) =
      (receive q (c.ceiling-used.toNat) (frames.map Frame.piece)).map
        (fun p => (p.1.registers,p.2)) := by
  induction frames generalizing q s used with
  | nil => simp [readFrames, receive, atCut]
  | cons frame rest ih =>
    have tail : ∀ f ∈ rest, Frame.valid f := fun f h => wire f (List.mem_cons_of_mem _ h)
    cases frame with
    | ping | pong => exact ih atCut valid tail
    | data size bytes =>
      have len : size.toNat = bytes.length := wire (.data size bytes) (by simp)
      have charged := debit used size valid
      rw [len] at charged
      simp only [readFrames, List.map_cons, Frame.piece, receive]
      by_cases fits : bytes.length ≤ c.ceiling-used.toNat
      · rw [ite_eq_left fits] at charged ⊢
        obtain ⟨u, hu, sum⟩ := Option.map_eq_some_iff.mp charged
        have scanned := feed_refines decode q s atCut bytes
        cases raw : Feed next s bytes <;> cases model : run q bytes <;> simp_all
        rename_i z t
        have room : u.toNat ≤ c.ceiling := by omega
        have same : c.ceiling-used.toNat-bytes.length = c.ceiling-u.toNat := by omega
        rw [same]
        exact ih scanned room
      · rw [ite_eq_right fits] at charged ⊢
        have none := Option.map_eq_none_iff.mp charged
        simp [none]

theorem frame_completion (c : Limits) (debit : Charges c take) (decode : Refines next)
    (atCut : s.normalize = q.registers) (valid : used.toNat ≤ c.ceiling)
    (wire : ∀ frame ∈ frames, Frame.valid frame) :
    (∃ s' used', readFrames take next s used frames = some (s',used') ∧ s'.left = 0) ↔
      Completes q (c.ceiling-used.toNat) (payload (frames.map Frame.piece)) := by
  rw [← fragmented]
  have eq := frame_projection c debit decode atCut valid wire
  cases raw : readFrames take next s used frames <;>
    cases model : receive q (c.ceiling-used.toNat) (frames.map Frame.piece) <;> simp_all
  rename_i a b
  obtain ⟨rawState, count⟩ := a
  obtain ⟨modelState, room⟩ := b
  change (rawState.normalize = modelState.registers ∧ _) at eq
  have left := congrArg Registers.left eq.1
  have keep : rawState.normalize.left = rawState.left := by
    unfold Registers.normalize
    split <;> simp_all [State.registers, State.slots]
  rw [keep] at left
  cases modelState <;> simp_all [State.registers, State.slots]

end Koto.Protocol.WebSocket.Text
