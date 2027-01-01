import Progress
import Proof.ReplayJSON

open Koto.Port.Tournament.Regroup

-- The two histories contain the exchanges observed on each side of
-- the change. Replay reconstructs the schedules from the trees.
structure History where
  positions : Positions
  past : List Hop
  now : List Hop
  later : List Hop
  deriving Lean.FromJson

structure Request where
  old : Network
  proposals : List Network
  award : Option Nat
  positions : Positions
  deriving Lean.FromJson

structure Round where
  opening : Network
  collection : History
  installed : Network
  delivery : History
  forwarded : Nat
  replies : List (Nat × Nat)
  deriving Lean.FromJson

private def quoteValue {α : Type} [Repr α] (x : α) := (repr x).pretty.replace "\n" " "

private def quoteHistory (name : String) (h : History) : IO Unit := do
  IO.println s!"def {name}Positions : Positions := {quoteValue h.positions}"
  IO.println s!"def {name}Past : List Hop := {quoteValue h.past}"
  IO.println s!"def {name}Now : List Hop := {quoteValue h.now}"
  IO.println s!"def {name}Later : List Hop := {quoteValue h.later}"

-- The first line selects the replay checks. The driver prints the rest
-- only after Lean has verified the corresponding exchanges.
private def Round.summary (r : Round) : String :=
  let b := r.collection
  let a := r.delivery
  "phases\n" ++
    s!"  Private bids     {b.past.length} completed, {b.now.length} remaining\n" ++
    s!"  Private awards   {a.past.length} completed, {a.now.length} remaining in the north, {a.later.length} in the south\n"

-- During play, return the decision for each proposed change. After play,
-- quote the submitted cut and observed results for an independent replay.
def main (args : List String) : IO Unit := do
  let file :: rest := args | throw (IO.userError "expected a file of proposed cuts")
  let json ← IO.ofExcept (Koto.ReplayJSON.parse (← IO.FS.readFile file))
  if rest == ["phase"] then
    let r : Request ← IO.ofExcept (Lean.fromJson? json)
    let phase := r.award.elim Phase.bid Phase.award
    let plans := choices phase r.old r.positions r.proposals
    return ← IO.println (Lean.toJson plans).compress
  let (cuts, next) : List Cut × Network ← IO.ofExcept (Lean.fromJson? json)
  let c :: _ := cuts | throw (IO.userError "no proposed switch")
  match rest with
  | [] => IO.println (Lean.toJson (cuts.map accept, rebind c.next next)).compress
  | [path] | [path, _] =>
    let raw ← IO.ofExcept (Koto.ReplayJSON.parse (← IO.FS.readFile path))
    IO.println s!"def initial : Cut := {quoteValue c}"
    let (installed, forwarded, replies, summary) ← match raw with
      | .arr _ => do
        -- Earlier recordings started with all bids submitted.
        let (n,rs) : Nat × List (Nat × Nat) ← IO.ofExcept (Lean.fromJson? raw)
        pure (next,n,rs,"waiting\n  Recording starts after bidding. Partial histories were not checked.\n")
      | _ => do
        let r : Round ← IO.ofExcept (Lean.fromJson? raw)
        IO.println s!"def opening : Network := {quoteValue r.opening}"
        IO.println s!"def paused : Network := {quoteValue next}"
        quoteHistory "bid" r.collection
        quoteHistory "award" r.delivery
        pure (r.installed,r.forwarded,r.replies,r.summary)
    IO.println ("def proposed : Cut := { initial with next := " ++ quoteValue installed ++ " }")
    IO.println s!"def forwarded : Nat := {forwarded}"
    IO.println s!"def outcomes : List (Nat × Nat) := {quoteValue replies}"
    if let [_, report] := rest then IO.FS.writeFile report summary
  | _ => throw (IO.userError "expected a phase request, cuts alone, or outcomes and an optional report path")
