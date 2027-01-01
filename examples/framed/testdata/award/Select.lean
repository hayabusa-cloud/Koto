import Placement
import Proof.ReplayJSON

open Koto.Port.Tournament.Schedule
open Koto.Port.Native.Policy (Budget)

deriving instance Lean.FromJson, Lean.ToJson for Budget

deriving instance Lean.ToJson for Jobs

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
    throw (IO.userError "supply a provider, deadline, list of host budgets and at least two bid:ready pairs")
  let framed ← match provider with
    | "framed" => pure true
    | "stream" => pure false
    | _ => throw (IO.userError "expected framed or stream")
  let some due := cap.toNat? | throw (IO.userError "expected a deadline in service units")
  let hosts : List Budget ← IO.ofExcept (Koto.ReplayJSON.parse pool >>= Lean.fromJson?)
  let some seats := rows.mapM parseSeat | throw (IO.userError "expected bid 0..2 and readiness 0..63")
  unless seats.length ≥ 2 do throw (IO.userError "the table needs two or more seats")
  let some t := choose seats | throw (IO.userError "placement failed validation")
  let need := required framed seats.length
  let plan := match place framed hosts seats.length with
    | some jobs => if t.cost ≤ due then s!"[{render t},{(Lean.toJson jobs).compress}]" else "null"
    | none => "null"
  IO.println s!"[{t.cost},{(Lean.toJson need).compress},{plan}]"
