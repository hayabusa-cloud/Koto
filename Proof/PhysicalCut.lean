import Proof.KernelSites

/-! What the owner has to observe for a safe release. Physical uses and
    request identities can differ. A delayed report is harmless to safety
    exactly while another recorded borrower covers the same resource. -/
namespace Koto.Kernel.Sites
open Installed (Host Partition)
open Sequence (Resource)

variable {loans : Lifetime.Loans} {h : Host} {initial : List Resource}
  {r : Resource} {α : Type}

theorem release_iff (part : Partition initial h) (held : r ∈ h.held) :
    (settle loans h (.inr r)).isSome ↔ Lifetime.Clear loans h.ledger r := by
  simp [settle,Installed.observe,Execution.retire,Lifetime.advance,part.2 r held]

/-- Borrowers outstanding at this cut, supplied by the provider. -/
def Uses (pending : List α) (uses : α → List Resource) (r : Resource) :=
  ∃ a ∈ pending, r ∈ uses a

/-- The weakest condition on a cut for safety of every held slot.
    Recheck at every cut, since a covering borrower can finish. -/
theorem coverage (part : Partition initial h) (loans : Lifetime.Loans)
    (pending : List α) (uses : α → List Resource) :
    (∀ r ∈ h.held, (settle loans h (.inr r)).isSome → ¬Uses pending uses r) ↔
    (∀ r ∈ h.held, Uses pending uses r → Uses h.ledger.live loans r) := by
  have clear (r) : Lifetime.Clear loans h.ledger r ↔ ¬Uses h.ledger.live loans r := by
    simp [Lifetime.Clear,Uses]
  constructor
  · intro safe r held busy
    apply Classical.byContradiction
    intro miss
    exact safe r held ((release_iff part held).mpr ((clear r).mpr miss)) busy
  · intro cover r held permitted busy
    exact (clear r).mp ((release_iff part held).mp permitted) (cover r held busy)

/-- Equality of busy resources also rules out unnecessary waiting. -/
theorem exact_clearance (part : Partition initial h) (loans : Lifetime.Loans)
    (pending : List α) (uses : α → List Resource) :
    (∀ r ∈ h.held, (settle loans h (.inr r)).isSome ↔ ¬Uses pending uses r) ↔
    (∀ r ∈ h.held, Uses pending uses r ↔ Uses h.ledger.live loans r) := by
  have clear (r) (held : r ∈ h.held) :
      (settle loans h (.inr r)).isSome ↔ ¬Uses h.ledger.live loans r := by
    rw [release_iff part held]
    simp [Lifetime.Clear,Uses]
  constructor
  · intro eq r held
    have iffNeg := (eq r held).symm.trans (clear r held)
    simpa using not_congr iffNeg
  · intro eq r held
    exact (clear r held).trans (not_congr (eq r held).symm)

/-- A single view cannot support both safety and immediate release if
    an admission can be invisible. This applies to any release algorithm
    using that view, even one retaining the entire observation history. -/
theorem invisible {View : Type} (allow : View → Resource → Bool)
    (a b : View) (same : a = b) (xs ys : List α) (uses : α → List Resource)
    (free : ¬Uses xs uses r) (busy : Uses ys uses r) :
    ¬((¬Uses xs uses r → allow a r = true) ∧ (allow b r = true → ¬Uses ys uses r)) := by
  rintro ⟨yes,no⟩
  exact no (same ▸ yes free) busy

end Koto.Kernel.Sites
