import Referee

/-! Which new spectators can read the shared referee after both inputs?
    The role, both tables and their proof come from the exported image. -/
namespace Spectator
open Koto Koto.Role Sharing

def read (question : Nat → Bool) : Kernel.View Nat where
  test t := t = question
  unary _ := False
  binary _ := False

/-- A scoreboard can ask whether the current send announces a goal. -/
def goal (pc : Nat) : Bool :=
  (expanded.observe pc).2 == EndpointTarget.actionTag (.send (.bool true))

theorem scoreboard : (expanded.view.link (read goal)).Keeps projection.conversion := by
  apply (reuse _).mpr
  constructor
  · exact expanded.view.equivalence.refl
  · intro t ht x y h
    have e : expanded.observe x = expanded.observe y := by
      simpa using h _ (.ask ⟨expanded.observe y, rfl⟩)
    change t = goal at ht
    simp [ht,goal,e]
  · intro _ f
    exact False.elim f
  · intro _ f
    exact False.elim f

/-- Two possible saves are about to be announced to the striker. -/
theorem saves :
    run (target original) 0 [⟨true,true⟩,⟨true,true⟩] = some ([7,7],2) ∧
    run (target original) 0 [⟨true,false⟩,⟨true,false⟩] = some ([7,7],9) ∧
    projection.conversion.encode 2 = projection.conversion.encode 9 := by
  decide +kernel

/-- A replay display also wants the side of the save. There is no way to
    recover that answer from the shared address alone. -/
theorem side_unavailable (side : Nat → Bool) (different : side 2 ≠ side 9) :
    ¬ (expanded.view.link (read side)).Keeps projection.conversion := by
  intro kept
  exact different (kept.separates saves.2.2 side (.ask (.inr rfl)))

#print axioms scoreboard
#print axioms saves
#print axioms side_unavailable
end Spectator
