import Proof.RoleProjection
import Keeper
import Series

/-! Compare a recording of one keeper with the projection of the linked match.
    The local proof and the schedule are generated independently. -/
open Koto.Role Koto.Role.Execution Koto.RoleTrace

namespace KeeperCheck

def scheduledWord := Network.project 2 (lead ++ Network.repeatRounds period 1)

theorem criterion : Criterion events scheduledWord :=
  safe.rendezvous Recurring.checked (repeated 1).2 (i := 2) (by rfl)

/-- Only the committed length and the received bits remain to check.
    The theorem recovers the directions sent on both kicks. -/
theorem agrees : (history events).IsPrefix (wire scheduledWord) := by
  apply criterion.mpr
  decide +kernel

#print axioms agrees

end KeeperCheck
