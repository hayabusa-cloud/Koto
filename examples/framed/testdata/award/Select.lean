import Schedule

open Koto.Port.Tournament.Schedule

private def render : Layout → String
  | .leaf s => toString s.1.val
  | .fork left right => "[" ++ render left ++ "," ++ render right ++ "]"

private def parseSeat (text : String) : Option Seat := do
  let [bid,ready] := text.splitOn ":" | none
  let v ← bid.toNat?
  let t ← ready.toNat?
  guard (t ≤ 63)
  if h : v < 3 then some (⟨v,h⟩,t) else none

-- Emit only after checking the order, achieved cost and lower bound.
def main (args : List String) : IO Unit := do
  let cap :: pool :: rows := args | throw (IO.userError "supply a deadline, receipt limit and at least two bid:ready pairs")
  let some due := cap.toNat? | throw (IO.userError "expected a deadline in service units")
  let some limit := pool.toNat? | throw (IO.userError "expected a receipt limit")
  let some seats := rows.mapM parseSeat | throw (IO.userError "expected bid 0..2 and readiness 0..63")
  unless seats.length ≥ 2 do throw (IO.userError "the table needs two or more seats")
  let some t := choose seats | throw (IO.userError "placement failed validation")
  let need := slots seats.length
  if t.cost > due || need > limit then
    IO.println s!"[{t.cost},{need},null]"
  else
    IO.println s!"[{t.cost},{need},{render t}]"
