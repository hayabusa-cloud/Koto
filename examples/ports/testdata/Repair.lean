import Coverage

/-! Which lost updates must a new transport carry? The sender knows
    what was issued and a lower bound on what the receiver saw. A repair
    must restore all future predictions, including refusals. -/
open Koto Koto.Port Koto.Port.Cut Koto.Port.Cut.Handoff
open Koto.Lifetime (Key)
open Coverage

namespace Repair

variable {n : Nat} (s : CutData (Fin n)) (l : Lifetime.Loans)

/-- If the receiver may lag, its label must still suffice for the
    intended tests after every common continuation of permissions. -/
def preserves (received issued : List Key) :=
  ∀ more, more ⊆ s.base.ledger.live →
    Robust s (Menu.report s l (received ++ more)) l s.base (issued ++ more)

theorem preserves_iff {received issued : List Key} (sub : received ⊆ issued) :
    preserves s l received issued ↔ mask s l received = mask s l issued := by
  constructor
  · intro keep
    apply (residual s l _ _).mp
    intro more live
    constructor
    · rw [Coverage.ready_iff,Coverage.ready_iff]
      intro all q mem
      exact List.mem_append.mpr ((List.mem_append.mp (all mem)).imp_left (fun h => sub h))
    · intro full x y eq
      have row := (least s List.mem_finRange l s.base _ _).mp (keep more live) x y eq
      exact full x y (congrArg Fin.val row)
  · intro eq more _
    rw [label_eq s l eq,least s List.mem_finRange]
    exact fun _ _ h => Fin.ext h

/-- The sender may combine these keys in a single update without
    learning which of the unacknowledged grants arrived. -/
def pending (ack issued : List Key) :=
  (need s l).filter fun q => issued.contains q && !ack.contains q

private theorem covers {ack issued received batch : List Key}
    (yes : ack ⊆ received) (sub : received ⊆ issued) (valid : batch ⊆ issued)
    (enough : pending s l ack issued ⊆ batch) :
    mask s l (received ++ batch) = mask s l issued := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [mask,List.contains_iff_mem]
  constructor
  · exact fun h => (List.append_subset.mpr ⟨sub,valid⟩) h
  · intro mem
    by_cases seen : q.val ∈ ack
    · exact List.mem_append_left _ (yes seen)
    · exact List.mem_append_right _ (enough (List.mem_filter.mpr
        ⟨q.property,by simp [mem,seen]⟩))

/-- Exact, including when the replacement sends nothing. The sender
    may rely only on acknowledged permissions. -/
theorem minimum {ack issued batch : List Key} (known : ack ⊆ issued) (valid : batch ⊆ issued) :
    (∀ received, ack ⊆ received → received ⊆ issued →
      preserves s l (received ++ batch) issued) ↔ pending s l ack issued ⊆ batch := by
  constructor
  · intro restore q mem
    have eq := (preserves_iff s l (List.append_subset.mpr ⟨known,valid⟩)).mp
      (restore ack (by simp) known)
    simp [pending] at mem
    obtain ⟨needed,given,unseen⟩ := mem
    have hit := congrFun eq ⟨q,needed⟩
    simp [mask,given,unseen] at hit
    exact hit
  · intro enough received yes sub
    exact (preserves_iff s l (List.append_subset.mpr ⟨sub,valid⟩)).mpr
      (covers s l yes sub valid enough)

/-- Apply the table from the old cut over any intact new path. A
    previously unseen grant may also arrive again on the old path. -/
theorem replay (tags symbols kept plan machines e)
    (correct : ∀ x, Target.Layout.Represents plan (erase (localAt s x)) (machines x))
    (count : ∀ x y, (machines x).n = (machines y).n)
    (ok : Menu.Admits s l tags symbols kept e)
    (x : Fin n) {ack received issued : List Key}
    (yes : ack ⊆ received) (sub : received ⊆ issued) (live : issued ⊆ s.base.ledger.live)
    (later : List (List Key)) (bound : later.flatten ⊆ s.base.ledger.live) :
    Menu.applyBatches s l kept e
      (kept x,Menu.save kept plan machines e (kept x,Update.key plan (machines x)))
      received (Menu.report s l received x) (pending s l ack issued :: later) =
      some (Menu.report s l (issued ++ later.flatten) x) := by
  have valid : pending s l ack issued ⊆ issued := by
    intro q m
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
  have eq := covers s l yes sub valid (by simp)
  rw [Menu.replay s l tags symbols kept plan machines e correct count ok]
  · rw [List.flatten_cons,← List.append_assoc,label_eq s l eq]
  · rw [List.flatten_cons,← List.append_assoc,List.append_subset,List.append_subset]
    exact ⟨⟨sub.trans live,valid.trans live⟩,bound⟩

end Repair

#print axioms Repair.preserves_iff
#print axioms Repair.minimum
#print axioms Repair.replay
