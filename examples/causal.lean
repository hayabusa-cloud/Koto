import Proof.CausalCover
import Proof.CausalSchedule
import Lean.Data.Json

/-! Release decisions from original ledger schedules, and finite causal-cut certificates. -/

namespace CausalReplay

open Koto.Lifetime Koto.Lifetime.Causal
open Koto.Sequence (Resource)

private def edge (lane atIndex prior atPrior : Nat) : Dependency Nat :=
  ⟨⟨lane, atIndex⟩, ⟨prior, atPrior⟩⟩

private def shuffles : Nat → List (List Event) → List (List Event)
  | 0, _ => [[]]
  | fuel + 1, lanes => lanes.zipIdx.flatMap fun (lane, i) =>
      match lane with
      | [] => []
      | e :: rest => (shuffles fuel (lanes.set i rest)).map (e :: ·)

private def legal (edges : List (Dependency Nat)) (owner : Owners Nat) :
    Counts Nat → List Event → Bool
  | _, [] => true
  | x, e :: es =>
    let b := owner.role e
    let ready := edges.all fun d => d.event.lane != b || d.event.index != x b ||
      decide (d.requires.index < x d.requires.lane)
    ready && legal edges owner (nextCount x b) es

private def snapshot : IO Unit := do
  let buffer : Resource := ⟨.buffer, 0⟩
  let key (lane : Nat) : Key := ⟨lane, 1⟩
  let owners : Owners Nat := ⟨Key.token, fun _ => 0⟩
  let loans : Loans := fun q => if q.token == 1 || q.token == 2 then [buffer] else []
  let worker (i : Nat) : List Event := [.admit (key i), .cqe (key i) false]
  let lanes := [[.release buffer], worker 1, worker 2, [.admit (key 3)]]
  let scripts := fun i => lanes[i]?.getD []
  let roster := List.range 4
  let table := compileRelease loans owners scripts buffer roster
  let edges := [edge 3 0 1 1, edge 3 0 2 1]
  let early := fun b => if b == 1 || b == 2 then 2 else 0
  let late := fun b => if b == 3 then 1 else early b
  let earlyPlan := minimumProbes edges table early roster
  let latePlan := minimumProbes edges table late roster
  unless table == some [(1,2), (2,2)] && earlyPlan == some [1,2] && latePlan == some [3] do
    throw <| IO.userError "unexpected release table or minimum"
  let directAt := compileCheck edges table early (earlyPlan.getD [])
  let receiptAt := compileCheck edges table late (latePlan.getD [])
  let beforeRelease := fun (w : List Event) b =>
    (owners.project b (w.takeWhile (· != .release buffer))).length
  let mut legalCount := 0
  let mut accepts := 0
  for w in shuffles (lanes.map List.length |>.sum) lanes do
    if legal edges owners (fun _ => 0) w then
      legalCount := legalCount + 1
      let accepted := (execute loans {} w).isSome
      let counts := beforeRelease w
      unless directAt.eval counts == accepted && receiptAt.eval counts == accepted do
        throw <| IO.userError s!"compiled decision differs from the ledger: {repr w}"
      if accepted then accepts := accepts + 1
  let forged : List Event := worker 1 ++ [.admit (key 2), .admit (key 3), .release buffer, .cqe (key 2) false]
  unless !legal edges owners (fun _ => 0) forged && (execute loans {} forged).isNone &&
      receiptAt.eval (beforeRelease forged) do
    throw <| IO.userError "the forged receipt did not expose the missing premise"
  let afterChange := [edge 3 0 1 1]
  let witness := evidence afterChange late [3]
  let repaired := compileCheck afterChange table late [3]
  unless (roster.map witness) == [0,2,0,1] && receiptAt.eval witness &&
      !releaseReady table witness && !repaired.eval (beforeRelease forged) do
    throw <| IO.userError "failed to expose the least stale authorization or restore the direct check"
  let throughRelease := worker 1 ++ [.admit (key 3), .release buffer]
  let premature := throughRelease ++ worker 2
  unless legal afterChange owners (fun _ => 0) premature &&
      roster.map (beforeRelease premature) == roster.map witness &&
      (execute loans {} throughRelease).isSome &&
      (execute loans {} (throughRelease ++ [.admit (key 2)])).isNone do
    throw <| IO.userError "the least cut did not reproduce premature retirement in the ledger"
  IO.println s!"Snapshot buffer: table {repr table}, before receipt {repr earlyPlan}, after {repr latePlan}"
  IO.println s!"{accepts}/{legalCount} dependency-respecting schedules accepted; forged receipt distinguished"
  IO.println s!"After removing the second dependency, the least false authorization is {repr (roster.map witness)}."

private def reports : IO Unit := do
  let members : Nat → List Nat
    | 0 => [0,1,2,3]
    | 1 => [0,1,4]
    | _ => [2,3,5]
  let roster := [0,1,2]
  let deps := Cover.dependencies roster members
  let rows := Cover.obligations (Report := Nat) (List.range 6)
  let chosen := minimumProbes deps (some rows) (fun _ => 1) (roster.map Sum.inr)
  unless chosen == some [.inr 1, .inr 2] do throw <| IO.userError "incorrect covering reports"
  IO.println "Six borrowers: reports 1 and 2 suffice; choosing the largest report first needs three."

private def laneSet (mask : Nat) := (List.range 4).filter mask.testBit
private def graph (mask : Nat) : List (Dependency Nat) :=
  let pairs := [(1,0), (2,0), (2,1), (3,0), (3,1), (3,2)]
  pairs.zipIdx.filterMap fun ((b,a),i) => if mask.testBit i then some (edge b 0 a 0) else none

private def counts (cut : Nat) : Counts Nat := fun b => if cut.testBit b then 1 else 0

private def consistentAt (deps : List (Dependency Nat)) (x : Counts Nat) : Bool :=
  deps.all fun d => decide (x d.event.lane ≤ d.event.index) ||
    decide (d.requires.index < x d.requires.lane)

private def grid (dump : Bool) : IO Unit := do
  let mut profiles := 0
  let mut tests := 0
  for g in List.range 64 do
    let deps := graph g
    for cut in List.range 16 do
      let x := counts cut
      if consistentAt deps x then
        for obligation in List.range 16 do
          let table := some ((laneSet obligation).map (fun i => (i,1)))
          let best := minimumProbes deps table x (List.range 4)
          let certs := (List.range 16).map fun observed =>
            releaseReady table (evidence deps x (laneSet observed))
          unless best.isSome == releaseReady table x do
            throw <| IO.userError "full roster did not decide the cut"
          if let some bs := best then
            let t := compileCheck deps table x bs
            unless t.eval x && t.reads x == bs do throw <| IO.userError "chosen transcript differs"
          profiles := profiles + 1
          tests := tests + certs.length
          if dump then
            let bits := String.ofList (certs.map fun b => if b then '1' else '0')
            IO.println (Lean.Json.mkObj [("graph", Lean.toJson g), ("cut", Lean.toJson cut),
              ("rows", Lean.toJson obligation), ("certificates", Lean.toJson bits),
              ("best", Lean.toJson best)]).compress
  if !dump then IO.println s!"64 graphs, {profiles} cut/table pairs, {tests} candidate certificates"

private def changes : IO Unit := do
  let mut usable := 0
  let mut unreachable := 0
  let mut stale := 0
  for old in List.range 8 do
    let oldEdges := graph old
    for selected in List.range 8 do
      let probes := laneSet selected
      let oldFacts := evidence oldEdges (counts 7) probes
      for required in List.range 8 do
        let table := some ((laneSet required).map (fun i => (i,1)))
        if releaseReady table oldFacts then
          let check := compileCheck oldEdges table (counts 7) probes
          for graphID in List.range 8 do
            let newEdges := graph graphID
            let least := evidence newEdges (counts 7) probes
            let leastMask := ((List.range 3).filter (fun i => least i > 0)).foldl (fun m i => m + 2^i) 0
            let bad := (List.range 8).filter fun y => consistentAt newEdges (counts y) &&
              check.eval (counts y) != releaseReady table (counts y)
            for cap in List.range 8 do
              let fits := (leastMask &&& cap) == leastMask
              let failures := bad.filter fun y => (y &&& cap) == y
              if !fits then unreachable := unreachable + 1
              else if releaseReady table least then usable := usable + 1
              else stale := stale + 1
              unless failures.isEmpty == (!fits || releaseReady table least) do
                throw <| IO.userError "reuse test differs from direct comparison on the new cuts"
              if !failures.isEmpty then
                unless failures.contains leastMask && failures.all (fun y => (leastMask &&& y) == leastMask) do
                  throw <| IO.userError "proposed stale witness is not least"
  IO.println s!"Installed checks after a change: {usable} safe with reachable guard, {unreachable} unreachable guards, {stale} stale."

def run (args : List String) : IO Unit := do
  if args == ["--certificates"] then grid true
  else if args.isEmpty then snapshot; reports; grid false; changes
  else throw <| IO.userError "usage: causal.lean [--certificates]"

end CausalReplay

def main (args : List String) := CausalReplay.run args
