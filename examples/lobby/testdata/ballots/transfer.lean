import Proof

/-! Committed turns while a worker holds some FIFO routes for replacement. -/
namespace Koto.BallotTransfer

open Link Link.Buffered

/-- Install arbitrary temporary storage on the routes held by the worker. -/
def withHeld (s : Room n) (held : Route → Bool) (storage : Queues) : Room n :=
  ⟨s.roles, fun r => if held r then storage r else s.queues r⟩

def Avoids (held : Route → Bool) (turns : List Turn) : Prop :=
  ∀ e ∈ turns, ∀ r, held r = true → e.operation r = none

private theorem replay {old next : Capacity} {s t : Room n} {w : List Turn}
    (run : Run old s w t) (held : Route → Bool) (storage : Queues)
    (same : ∀ r, held r = false → next r = old r) (quiet : Avoids held w) :
    Run next (withHeld s held storage) w (withHeld t held storage) ∧
      ∀ r, held r = true → t.queues r = s.queues r := by
  induction run with
  | nil => exact ⟨.nil, fun _ _ => rfl⟩
  | @cons s e mid es t st _ ih =>
    have first (r) (h : held r = true) := quiet e (by simp) r h
    have rest : Avoids held es := fun f mem => quiet f (List.mem_cons_of_mem e mem)
    obtain ⟨tail, kept⟩ := ih rest
    constructor
    · apply Concurrent.Path.cons _ tail
      refine ⟨st.legal, st.role, drive_iff.mpr ?_⟩
      intro r
      cases h : held r with
      | false => simpa [withHeld, h, same r h] using (drive_iff.mp st.wire r)
      | true => simp [withHeld, h, first r h, serve]
    · intro r h
      have eq := drive_iff.mp st.wire r
      have untouched : s.queues r = mid.queues r := by simpa [first r h, serve] using eq
      exact (kept r h).trans untouched.symm

private theorem restore (s : Room n) (held : Route → Bool) (storage original : Queues)
    (same : ∀ r, held r = true → original r = s.queues r) :
    withHeld (withHeld s held storage) held original = s := by
  cases s with
  | mk roles queues =>
    apply congrArg (Room.mk roles)
    funext r
    cases h : held r with
    | false => simp [withHeld, h]
    | true => simpa [withHeld, h] using same r h

/-- A sequence that avoids the held lanes is possible in either representation.
    The exact old FIFO words can be restored even after other desks have advanced. -/
theorem disjoint_turns {old next : Capacity} (s t : Room n) (w : List Turn)
    (held : Route → Bool) (storage : Queues)
    (same : ∀ r, held r = false → next r = old r) (quiet : Avoids held w) :
    Run old s w t ↔
      Run next (withHeld s held storage) w (withHeld t held storage) ∧
      ∀ r, held r = true → t.queues r = s.queues r := by
  constructor
  · intro run
    exact replay run held storage same quiet
  · rintro ⟨physical, kept⟩
    have back := (replay physical held s.queues (fun r h => (same r h).symm) quiet).1
    rwa [restore s held storage s.queues (fun _ _ => rfl),
      restore t held storage s.queues (fun r h => (kept r h).symm)] at back

#print axioms disjoint_turns

end Koto.BallotTransfer
