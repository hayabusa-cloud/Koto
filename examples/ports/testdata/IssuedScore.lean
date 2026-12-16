import Issued

/-! Evaluate the actual scoreboard certificate inside the kernel. The
    worker may receive the two board grants in either order. -/
open Koto Koto.Port Koto.Port.Cut.Handoff

namespace IssuedScore

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def turns := List.finRange spec.turns.length
def rows (e : Encoding (Fin spec.turns.length)) :=
  (turns.map e.tag,finalState.ledger.live.map fun q => turns.map (e.packet q))

/-- The table has one tag per turn and a symbol column for each of the
    three live requests in ledger order (clock, board, board). -/
theorem table :
    (spec.solution loans finalState).map rows =
      some ([0,0,1,0,1,1],[[0,1,0,1,0,1],[0,1,2,3,4,5],[0,1,2,3,4,5]]) := by
  decide +kernel

theorem feasible : ∃ e, Menu.Admits (spec.problem finalState) loans
    spec.tags spec.symbols spec.kept e := by
  apply Classical.byContradiction
  intro h
  have := table
  rw [rejected.mpr h] at this
  contradiction

def oneTag : Specification := {spec with tags := 1}

/-- With identical turns and packet budgets the sender cannot rely on
    the lane alone while the board is still borrowed. -/
theorem tight : ¬ ∃ e, Menu.Admits (oneTag.problem finalState) loans
    oneTag.tags oneTag.symbols oneTag.kept e := by
  apply (oneTag.refusal loans finalState).mp
  have no : (oneTag.solution loans finalState).isSome = false := by decide +kernel
  simpa using no

#print axioms table
#print axioms feasible
#print axioms tight

end IssuedScore
