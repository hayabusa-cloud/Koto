import Proof.Audit

/-! Retrying a ballot read with a surviving stream owner. -/

namespace Koto.Protocol.QUIC.Vote

/-- The width and acknowledged prefix fit one nine-way interval, including
    both an unconsumed eight-byte field and an already consumed field. -/
theorem remaining_at (start width cut : Nat) (bounded : width ≤ 8) (within : cut ≤ width) :
    CursorReceipt.distance 0 9 (start+cut) ((start+width) % 9) = width-cut := by
  have exactDistance := CursorReceipt.distance_exact 0 9 (start+cut) ⟨width-cut, by omega⟩
  simpa only [Nat.add_zero, Nat.zero_add, show start+cut+(width-cut) = start+width by omega] using exactDistance

/-- Acknowledging exactly the remaining distance leaves the whole continuation
    input in the stream. Retrying that acknowledgment then credits zero bytes. -/
theorem credit_retry (start cut : Nat) (field tail : List UInt8)
    (bounded : field.length ≤ 8) (within : cut ≤ field.length) :
    let code := (start+field.length) % 9
    (((field ++ tail).drop cut).drop (CursorReceipt.distance 0 9 (start+cut) code)) = tail ∧
      CursorReceipt.distance 0 9 (start+field.length) code = 0 := by
  simp only [remaining_at _ _ _ bounded within, List.drop_drop,
    show cut + (field.length - cut) = field.length by omega, List.drop_left,
    remaining_at _ _ _ bounded (Nat.le_refl _), Nat.sub_self, and_self]

/-- The holder of the receipt can lose every intermediate worker reply. -/
theorem resume_at (start : Nat) (h : UInt8) (previous future : List UInt8)
    (pending : (consume (h :: previous)).2 = 0) :
    let atCursor := start + (h :: previous).length
    let code := (start + wireBytes h) % 9
    resume (CursorReceipt.distance 0 9 atCursor code) future = observe ((h :: previous) ++ future) := by
  have short := (consume_incomplete h previous).1 pending
  have widths := wireBytes_cases h
  change resume (CursorReceipt.distance 0 9 _ _) _ = _
  rw [remaining_at _ _ _ (by omega) (Nat.le_of_lt short)]
  exact (resume_exact pending future).symm

/-- Even restricting the encoder to fields of width eight, a retryable end
    report needs nine words if every cut from before to after credit is possible. -/
theorem retry_messages (m : Nat) :
    (∃ (send : Nat → Fin m) (read : Nat → Fin m → Nat),
      ∀ start cut, cut ≤ 8 → read (start+cut) (send (start+8)) = 8-cut) ↔ 9 ≤ m := by
  constructor
  · rintro ⟨send, read, ok⟩
    apply (CursorReceipt.messages 0 9 m (by decide)).1
    refine ⟨fun e => send (e+8), fun c => read (c+8), ?_⟩
    intro c i
    have hi : i.val ≤ 8 := by have := i.isLt; omega
    have one := ok (c+i.val) (8-i.val) (by omega)
    simpa only [Nat.zero_add, Nat.add_zero, show c+i.val+(8-i.val) = c+8 by omega,
      show 8-(8-i.val) = i.val by omega] using one
  · intro fits
    exact ⟨fun e => ⟨e%9, by have := Nat.mod_lt e (by decide : 0 < 9); omega⟩,
      fun c code => CursorReceipt.distance 0 9 c code.val,
      fun start cut within => remaining_at start 8 cut (Nat.le_refl _) within⟩

/-- After final credit the cursor and any report written from the common
    prefix cannot reconstruct the delivered vote. Its bit must survive too. -/
theorem released_vote_needs_result (save : List UInt8 → α)
    (read : α → Nat → List UInt8 → Option (Nat × List UInt8)) :
    let headBytes : List UInt8 := [0xc0,0,0,0,0,0,0]
    ¬ (∀ finalByte : UInt8, read (save headBytes) 8 [14] = observe (headBytes ++ [finalByte,14])) := by
  dsimp only
  intro all
  have impossible := (all 0).symm.trans (all 1)
  exact (by decide : observe ([0xc0,0,0,0,0,0,0] ++ [0,14]) ≠
    observe ([0xc0,0,0,0,0,0,0] ++ [1,14])) impossible

/-- Even for eight-byte ballots alone, shifting the field start realizes
    the whole interval of cuts at the same surviving ring slot. -/
theorem ring_messages (q m : Nat) (pos : 0 < q) :
    (∃ (send : Nat → Fin m) (read : Nat → Fin m → Nat),
      ∀ start cut, cut ≤ 8 → read ((start+cut)%q) (send (start+8)) = 8-cut) ↔
      9 ≤ q ∧ q ≤ m * (q/9) := by
  rw [← CursorReceipt.Ring.messages q 0 9 m pos (by decide)]
  constructor
  · rintro ⟨send, read, ok⟩
    refine ⟨fun e => send (e+8), fun s => read ((s+8)%q), ?_⟩
    intro c i
    have hi : i.val ≤ 8 := by have := i.isLt; omega
    simpa only [Nat.mod_add_mod, Nat.add_zero, Nat.zero_add,
      show c+i.val+(8-i.val) = c+8 by omega, show 8-(8-i.val) = i.val by omega] using
      ok (c+i.val) (8-i.val) (by omega)
  · rintro ⟨send, read, ok⟩
    refine ⟨send, read, fun start cut within => ?_⟩
    simpa only [Nat.add_zero, Nat.zero_add, show start+cut+(8-cut) = start+8 by omega] using
      ok (start+cut) ⟨8-cut, by omega⟩

/-- On a 128-slot ring one more possible end word eliminates a nine-state
    owner field. Both end alphabets still fit in four fixed bits. -/
theorem ring128_tradeoff (m : Nat) :
    (CursorReceipt.Ring.Admits 128 0 9 m ↔ 10 ≤ m) ∧
    ((∃ (extra : Nat → Fin m) (send : Nat → Fin 9) (read : Nat × Fin m → Fin 9 → Nat),
      CursorReceipt.Recovers 0 9 send (fun c => read (c%128, extra c))) ↔ 9 ≤ m) := by
  constructor
  · rw [CursorReceipt.Ring.messages _ _ _ _ (by decide) (by decide)]
    change (9 ≤ 128 ∧ 128 ≤ m * 14) ↔ _
    omega
  · exact CursorReceipt.Ring.auxiliary_messages 128 0 9 m (by decide) (by decide)

#koto_audit ring128_tradeoff
#koto_audit ring_messages
#koto_audit step_width
#koto_audit resume_before_credit
#koto_audit remaining_at
#koto_audit credit_retry
#koto_audit resume_at
#koto_audit retry_messages
#koto_audit released_vote_needs_result

#koto_audit readChunks_exact
#koto_audit plan_in_bounds
#koto_audit inspection_exact
#koto_audit two_spans
#koto_audit two_probes
#koto_audit step_correct
#koto_audit positive_credit
#koto_audit whole_field_window
#koto_audit one_probe_insufficient
#koto_audit resume_exact
#koto_audit advance_exact
#koto_audit equivalence
#koto_audit messages_for
#koto_audit messages

end Koto.Protocol.QUIC.Vote
