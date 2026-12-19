import Schedule
import Lean.Data.Json

open Koto.Port.Tournament.Schedule
open Koto.Port.Native.Policy (Budget)

deriving instance Lean.FromJson, Lean.ToJson for Budget

private instance (a b : Budget) : Decidable (a.Fits b) := by
  unfold Budget.Fits
  infer_instance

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
  let provider :: cap :: pool :: rows := args |
    throw (IO.userError "supply a provider, deadline, budget and at least two bid:ready pairs")
  let framed ← match provider with
    | "framed" => pure true
    | "stream" => pure false
    | _ => throw (IO.userError "expected framed or stream")
  let some due := cap.toNat? | throw (IO.userError "expected a deadline in service units")
  let room : Budget ← IO.ofExcept (Lean.Json.parse pool >>= Lean.fromJson?)
  let some seats := rows.mapM parseSeat | throw (IO.userError "expected bid 0..2 and readiness 0..63")
  unless seats.length ≥ 2 do throw (IO.userError "the table needs two or more seats")
  let some t := choose seats | throw (IO.userError "placement failed validation")
  let need := required framed seats.length
  let plan := if t.cost ≤ due ∧ need.Fits room then render t else "null"
  IO.println s!"[{t.cost},{(Lean.toJson need).compress},{plan}]"
