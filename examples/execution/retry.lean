import Proof.Retry

open Koto.Retry

/-- Grow the flag and acknowledge this request's input bit. -/
private def mark (key s : Bool) : Bool × Bool := (s || key, key)

/-- Returning the current flag after the same update makes the reply depend on later writers. -/
private def current (key s : Bool) : Bool × Bool := (s || key, s || key)

/-- Each delivery sets the flag to its own key. An intervening key can undo it. -/
private def write (key _ : Bool) : Bool × Bool := (key, key)

/-- Repeating test-and-set leaves the flag set but changes the old-value reply. -/
private def swap (_ : Unit) (s : Bool) : Bool × Bool := (true, s)

example (s : Bool) (history : List Bool) : Agrees mark s history := by
  apply (install mark [false,true] [false,true] (by intro x; cases x <;> simp)
    (by intro x; cases x <;> simp)).mp
  decide

example (s key : Bool) : Agrees write s [key,key] := by cases s <;> cases key <;> decide
example : counterexample [false,true] [false,true] current = some (false,[false,true,false]) := by decide
example : counterexample [false,true] [false,true] write = some (false, [false,true,false]) := by decide
example : counterexample [false,true] [()] swap = some (false, [(),()]) := by decide

#eval counterexample [false,true] [false,true] mark
#eval counterexample [false,true] [false,true] current
#eval counterexample [false,true] [false,true] write
#eval counterexample [false,true] [()] swap
