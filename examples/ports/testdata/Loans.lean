import Early
import settlement

/-! Each player precedes its court in the manifest. The players at
    tables 0, 2, 4 and 6 can already delegate. At the other four tables
    no available choice requires the frame to change hands. -/
open Koto Koto.Port

theorem early_loans (m : Nat → Lifetime.Loans) (b : Nat → Cursor)
    (owned : ∀ i row, rows[i]? = some row → ∀ q ∈ (b i).ledger.live,
      ∀ r ∈ m i q, r ∈ row.service.final.held) (d : Nat) :
    Cut.PreservesThrough (Cut.graph plan) ceilings (Cut.changedLimits plan messages tickets rows m b)
      reported d ↔
    ∀ i ∈ [0,4,8,12], 0 < d → Lifetime.Clear (m i) (b i).ledger ⟨.buffer,0⟩ := by
  refine (Cut.loan_iff checkedRounds locations.1 relinquishments m b owned d).trans ?_
  simp [held, relinquishRounds, Nat.succ_le_iff]

#print axioms early_loans
