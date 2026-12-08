import Proof.ReleasePlan
import Lean.Data.Json

/-! Exhaust all order-preserving interleavings of small fixed scripts. Compare
the original ledger with precompiled release tables and try a ready-first schedule. -/

namespace RetirementReplay

open Koto Koto.Lifetime
open Sequence (Resource)

private def buf (i : Nat) : Resource := ⟨.buffer, i⟩
private def key (i : Nat) (generation : Nat := 0) : Key := ⟨i, generation⟩
private def owners : Owners Nat := ⟨Key.token, Resource.name⟩

private structure Fixture where
  name : String
  lanes : List (List Event)
  loans : Loans

private def shuffles : Nat → List (List Event) → List (List Event)
  | 0, _ => [[]]
  | fuel+1, lanes => lanes.zipIdx.flatMap fun (lane, i) =>
    match lane with
    | [] => []
    | e :: tail => (shuffles fuel (lanes.set i tail)).map (e :: ·)

private abbrev Tables := List (Option (List (Nat × Nat)))

private def allowed (tables : Tables) (counts : Nat → Nat) : Event → Bool
  | .release r => releaseReady (tables[r.name]?.join) counts
  | _ => true

private def increment (counts : Nat → Nat) (b : Nat) : Nat → Nat :=
  fun i => if i = b then counts i + 1 else counts i

private def runTables (tables : Tables) (counts : Nat → Nat) : List Event → Bool
  | [] => true
  | e :: rest =>
    allowed tables counts e && runTables tables (increment counts (owners.role e)) rest

/-- Select the first ready head. A blocked nonempty set of queues gives `none`. -/
private def construct (tables : Tables) : Nat → (Nat → Nat) → List (List Event) → Option (List Event)
  | 0, _, _ => some []
  | fuel+1, counts, lanes => do
    let (i, e, tail) ← lanes.zipIdx.findSome? fun (lane, i) =>
      match lane with
      | [] => none
      | e :: tail => if allowed tables counts e then some (i, e, tail) else none
    let rest ← construct tables fuel (increment counts i) (lanes.set i tail)
    return e :: rest

private structure Totals where
  fixtures : Nat := 0
  schedules : Nat := 0
  accepted : Nat := 0
  feasible : Nat := 0
  handoffs : Nat := 0

private def eventJSON (e : Event) : Lean.Json :=
  let request (kind : String) (q : Key) := Lean.Json.mkObj [
    ("kind", Lean.toJson kind), ("token", Lean.toJson q.token), ("generation", Lean.toJson q.generation)]
  match e with
  | .admit q => request "admit" q
  | .result q => request "result" q
  | .cancel q => request "cancel" q
  | .cqe q true => request "more" q
  | .cqe q false => request "terminal" q
  | .release r => Lean.Json.mkObj [("kind", "release"), ("buffer", Lean.toJson r.name)]

private def exportFixture (f : Fixture) (marks : Array Char) : Lean.Json := Id.run do
  let keys := (f.lanes.flatten.filterMap fun e =>
    match e with | .admit q => some q | _ => none).eraseDups
  let book := keys.map fun q => Lean.Json.mkObj [
    ("token", Lean.toJson q.token), ("generation", Lean.toJson q.generation),
    ("buffers", Lean.toJson ((f.loans q).map Resource.name))]
  return Lean.Json.mkObj [("name", Lean.toJson f.name), ("loans", Lean.toJson book),
    ("lanes", Lean.toJson (f.lanes.map (List.map eventJSON))),
    ("accepted", Lean.toJson (String.ofList marks.toList))]

private def check (f : Fixture) (dump : Bool) (totals : Totals) : IO Totals := do
  let roster := List.range f.lanes.length
  let scripts := fun i => f.lanes[i]?.getD []
  let tables := roster.map fun i => compileRelease f.loans owners scripts (buf i) roster
  let localsOK := f.lanes.all fun lane => (execute f.loans {} lane).isSome
  let fuel := (f.lanes.map List.length).sum
  let mut marks := #[]
  let mut accepted := 0
  let mut handoffs := 0
  for w in shuffles fuel f.lanes do
    let direct := (execute f.loans {} w).isSome
    let original := runTables tables (fun _ => 0) w
    if direct != (localsOK && original) then
      throw <| IO.userError s!"{f.name}: release test differs on {repr w}"
    for pos in List.range (w.length + 1) do
      let past := w.take pos
      let seen := fun b => (owners.project b past).length
      let remaining := tables.map fun table => remainingRelease table seen
      let resumed := runTables tables (fun _ => 0) past && runTables remaining (fun _ => 0) (w.drop pos)
      if resumed != original then throw <| IO.userError s!"{f.name}: handoff differs at {pos}"
      handoffs := handoffs + 1
    if direct then accepted := accepted + 1
    marks := marks.push (if direct then '1' else '0')
  let built := if localsOK then construct tables fuel (fun _ => 0) f.lanes else none
  if built.isSome != (accepted > 0) then throw <| IO.userError s!"{f.name}: feasibility differs"
  if let some w := built then
    unless (execute f.loans {} w).isSome && roster.all (fun b => owners.project b w == scripts b) do
      throw <| IO.userError s!"{f.name}: invalid constructed schedule"
  if dump then IO.println (exportFixture f marks).compress
  else if !f.name.startsWith "grid-" then
    IO.println s!"{f.name}  {accepted}/{marks.size} admitted, tables {repr tables}"
  return ⟨totals.fixtures + 1, totals.schedules + marks.size, totals.accepted + accepted,
    totals.feasible + (if built.isSome then 1 else 0), totals.handoffs + handoffs⟩

private def fixtures : List Fixture := Id.run do
  let a := buf 0
  let b := buf 1
  let x := key 0
  let y := key 1
  let z := key 2
  let later := key 1 1
  let waiting := [.admit y, .result y, .cancel y, .cqe y true, .cqe y false, .admit later]
  let firstLoan : Loans := fun q => if q = y then [a] else []
  let exchange : Loans := fun q => if q = x then [b] else if q = y then [a] else []
  return [
    ⟨"nonterminal", [[.release a], waiting], firstLoan⟩,
    ⟨"generation", [[.release a], [.admit y, .cqe y false, .admit later,
      .cqe later true, .cqe later false]], fun q => if q = later then [a] else []⟩,
    ⟨"missing", [[.release a], [.admit y, .result y, .cancel y, .cqe y true]], firstLoan⟩,
    ⟨"cycle", [[.admit x, .release a, .cqe x false], [.admit y, .release b, .cqe y false]], exchange⟩,
    ⟨"cycle-broken", [[.admit x, .release a, .cqe x false], [.admit y, .cqe y false, .release b]], exchange⟩,
    ⟨"two-lenders", [[.release a], [.admit y, .result y, .cqe y false, .admit later],
      [.admit z, .cqe z false, .admit (key 2 1)]], fun q => if q = y ∨ q = z then [a] else []⟩,
    ⟨"unrelated", [[.release a], waiting], fun _ => []⟩]

private def scripts (i : Nat) : List (List Event) := Id.run do
  let q := key i
  let histories : List (List Event) := [[.admit q, .cqe q false],
    [.admit q, .cqe q true, .cqe q false], [.admit q, .cancel q, .cqe q true]]
  return histories.flatMap fun h =>
    (List.range (h.length + 1)).map fun pos => h.take pos ++ .release (buf i) :: h.drop pos

private def gridLoans (left right : Nat) (q : Key) : List Resource :=
  let mask := if q.token = 0 then left else right
  ((List.range 2).filter fun n => mask.testBit n).map buf

def run (dump : Bool) : IO Unit := do
  let mut total : Totals := {}
  for f in fixtures do total ← check f dump total
  for (left,i) in (scripts 0).zipIdx do
    for (right,j) in (scripts 1).zipIdx do
      for l in List.range 4 do
        for r in List.range 4 do
          total ← check ⟨s!"grid-{i}-{j}-{l}-{r}", [left, right], gridLoans l r⟩ dump total
  if !dump then
    IO.println s!"{total.fixtures} fixtures, {total.schedules} schedules, {total.accepted} admitted, {total.feasible} feasible fixtures, {total.handoffs} handoff positions"

end RetirementReplay

def main (args : List String) : IO Unit := RetirementReplay.run (args == ["--words"])
