import Relay

/-! Check layouts against the endpoint in the generated client certificate. -/
open Koto.Port.Target

example : storage.width = 2 := by decide
example : ¬ Layout.room 1 0 endpoint.code := by
  intro alt
  have h := minimum 1 alt
  exact absurd h (by decide)

-- Aliasing the middle rank, forgetting a future read, storing a dead
-- input over a live rank and overallocating each fail independently.
example : ¬ (Layout.mk 2 [0,2,0,1]).valid endpoint.code := by decide
example : ¬ (Layout.mk 2 [0,2,1,2]).valid endpoint.code := by decide
example : ¬ (Layout.mk 2 [0,0,1,0]).valid endpoint.code := by decide
example : (Layout.mk 3 [0,3,1,2]).safe 0 endpoint.code ∧
    ¬ (Layout.mk 3 [0,3,1,2]).valid endpoint.code := by decide
