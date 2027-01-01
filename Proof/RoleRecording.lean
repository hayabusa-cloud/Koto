import Proof.RoleSites
import Proof.CompletionCapture
import Proof.ReplayJSON
import Proof.LoanInference

/-! Read the host's report separately from the Go replay. A report may
    include the observed offers, or ask for them from the checked role. -/
namespace Koto.Role.Recording
open Lean (Json)
open CompletionBatch.Capture (Input)

private def key (o : Json) : Except String Lifetime.Key := do
  return ⟨← o.getObjValAs? Nat "token", ← o.getObjValAs? Nat "generation"⟩

private def resourceNames (names : List String) (owned rs : List Sequence.Resource) :
    Except String (List String) := do
  unless decide rs.Nodup do throw "duplicate resource in reading or loan"
  rs.mapM fun r => do
    let some name := names[r.name]? | throw "unknown loan slot"
    unless owned[r.name]? == some r do throw "loan kind differs"
    return name

private def requests (root : Json) (names : List String) (owned : List Sequence.Resource)
    (loans : Lifetime.Loans) (log : List BranchExecution.Event)
    (busy : Option LoanInference.Samples) : Except String (List Lifetime.Key) := do
  unless (root.getObjVal? "busy").isOk == busy.isSome do throw "busy readings differ"
  let separate := (root.getObjVal? "owner_events").isOk
  let readings := busy.map fun bs => if separate then LoanInference.expand log bs else bs
  if let some samples := busy then
    let count := if separate then (Sites.receipts log).length else log.length
    unless samples.length == count + 1 &&
        (← root.getObjValAs? (List (List String)) "busy") ==
          (← samples.mapM (resourceNames names owned)) do throw "busy readings differ"
  if let some samples := readings then
    unless decide (LoanInference.Explains (LoanInference.cuts [] log samples) loans) do
      throw "loans do not explain the readings"
  let mut seen := []
  for o in ← root.getObjValAs? (Array Json) "requests" do
    let k ← key o
    unless k.token != 0 && k.generation != 0 && !seen.contains k do throw "role request differs"
    match readings with
    | none =>
      unless (← o.getObjValAs? (List String) "loans") ==
          (← resourceNames names owned (loans k)) do throw "role loans differ"
    | some samples =>
      unless (o.getObjVal? "loans").isOk == false &&
          loans k == LoanInference.inferLoans owned (LoanInference.cuts [] log samples) k do
        throw "inferred loans differ"
    seen := k :: seen
  return seen

private def poll (o : Json) (a : Sequence.Action) (r : Branch.Reply) : Except String Unit := do
  let control ← match ← o.getObjValAs? String "control" with
    | "ok" => pure Sequence.Control.ok
    | "wouldBlock" => pure .wouldBlock
    | "errMore" => pure .errMore
    | "fail" => do pure (.fail (← o.getObjValAs? Nat "error"))
    | _ => throw "unknown poll control"
  let value : Option Bool ← Lean.fromJson? (o.getObjValD "value")
  unless (← o.getObjValAs? String "kind") == "poll" &&
      (← o.getObjValAs? Nat "progress") == r.observation.progress &&
      control == r.observation.control && value.getD false == r.value do
    throw "poll differs"
  if a = .recv .bool then
    if control = .ok && value.isNone then throw "missing receive value"
  else if value.isSome then throw "unexpected receive value"

private def captures (root : Json) (count : Nat) : Except String (Array (List Input)) := do
  let mut gaps := Array.replicate (count + 1) []
  let mut prev := 0
  let batches : Option (Array Json) ← Lean.fromJson? (root.getObjValD "captures")
  for batch in batches.getD #[] do
    let i ← batch.getObjValAs? Nat "after"
    unless prev ≤ i && i ≤ count do throw "capture outside the recording"
    prev := i
    for notice in ← batch.getObjValAs? (Array Json) "notices" do
      let token ← notice.getObjValAs? Nat "token"
      let more ← notice.getObjValAs? Bool "more"
      gaps := gaps.modify i (Input.fetch ⟨token,more⟩ :: ·)
  return gaps

private def owner (o : Json) (seen : List Lifetime.Key) (captured : Bool)
    (e : Lifetime.Event) : Except String (Option Input) := do
  let k ← key o
  unless k ∈ seen do throw "undeclared request"
  let reported ← match ← o.getObjValAs? String "kind" with
    | "admit" => pure (Lifetime.Event.admit k)
    | "cancel" => pure (.cancel k)
    | "result" => pure (.result k)
    | "cqe" => do pure (.cqe k (← o.getObjValAs? Bool "more"))
    | _ => throw "unexpected owner event"
  unless reported = e do throw "owner event differs"
  return if captured && e == .admit k then some (.admit k) else none

/-- Check both projections. This reader never chooses an interleaving. -/
private def independent (names : List String) (s : Spec) (seen : List Lifetime.Key)
    (log : List BranchExecution.Event) (rows ownerRows : Array Json) : Except String Unit := do
  let calls := Sites.calls log
  let receipts := Sites.receipts log
  unless rows.size == calls.length && ownerRows.size == receipts.length do
    throw "worker or owner history length differs"
  for row in rows, c in calls do
    poll row c.1 c.2
  for row in ownerRows, receipt in receipts do
    match receipt with
    | .inl e =>
      let _ ← owner row seen false e
    | .inr r =>
      let some expected := names[r.name]? | throw "unknown release slot"
      unless s.owned[r.name]? == some r && (← row.getObj?).size == 2 &&
          (← row.getObjValAs? String "kind") == "release" &&
          (← row.getObjValAs? String "resource") == expected do
        throw "owner release differs"

/-- A serialized output slot observed through its cumulative returned blocks. -/
structure FrameSlot where
  token : Nat
  resource : Sequence.Resource
  cost : Nat
  blocks : List Nat

private def frameSlot (root : Json) (names : List String) (s : Spec)
    (frame : Option FrameSlot) : Except String Unit := do
  match root.getObjVal? "frame_slot", frame with
  | .error _, none => pure ()
  | .ok o, some m =>
    let some name := names[m.resource.name]? | throw "unknown frame resource"
    unless m.token > 0 && m.cost > 0 && m.resource.kind == .buffer &&
        s.owned[m.resource.name]? == some m.resource &&
        (← o.getObjValAs? Nat "token") == m.token &&
        (← o.getObjValAs? String "resource") == name &&
        (← o.getObjValAs? Nat "blocks_per_send") == m.cost &&
        (← o.getObjValAs? (List Nat) "returned_blocks") == m.blocks do
      throw "provider samples differ"
  | _, _ => throw "frame slot differs"

def check (root : Json) (s : Spec) (names : List String) (loans : Lifetime.Loans)
    (log : List BranchExecution.Event) (limit : Option Nat) (physical : Option (List Input))
    (frame : Option FrameSlot := none) (busy : Option LoanInference.Samples := none) :
    Except String Unit := do
  frameSlot root names s frame
  let seen ← requests root names s.owned loans log busy
  let rows ← root.getObjValAs? (Array Json) "events"
  let offers : Option (List Nat) ← Lean.fromJson? (root.getObjValD "offers")
  if let some actual := offers then
    unless actual == Execution.offers log do throw "recorded offers differ"
  unless (← Lean.fromJson? (root.getObjValD "max_noncommitting")) == limit &&
      (root.getObjVal? "captures").isOk == physical.isSome do throw "role recording differs"
  if let .ok raw := root.getObjVal? "owner_events" then
    if physical.isSome then throw "capture positions require an ordered history"
    return ← independent names s seen log rows (← raw.getArr?)
  unless rows.size == log.length do throw "role recording length differs"
  let gaps ← captures root rows.size
  let mut script := []
  for e in log, row in rows, i in [0:rows.size] do
    script := gaps[i]! ++ script
    match e with
    | .poll a r => poll row a r
    | .host ev =>
      if let .cqe _ _ := ev then
        if physical.isSome then
          unless (← row.getObjValAs? String "kind") == "cqe" do throw "not a delivery"
          script := Input.deliver (← row.getObjValAs? Nat "capture") :: script
          continue
      if let some input ← owner row seen physical.isSome ev then script := input :: script
  unless (gaps[rows.size]! ++ script).reverse == physical.getD [] do throw "capture order differs"

def replay (witness : ByteArray) (code : Branch.Code) (image : Bool)
    (data : ByteArray) (s : Spec) (names : List String) (loans : Lifetime.Loans)
    (log : List BranchExecution.Event) (limit : Option Nat) (physical : Option (List Input))
    (args : List String) (frame : Option FrameSlot := none)
    (busy : Option LoanInference.Samples := none) : IO Unit := do
  let [path, history] := args | throw <| IO.userError "expected a role and its trace"
  if image then
    let _ ← EndpointImage.replay witness code [path]
  else EndpointImage.checkSource witness path
  let bytes ← IO.FS.readBinFile history
  unless bytes == data do throw <| IO.userError "role trace bytes differ"
  let some text := String.fromUTF8? bytes | throw <| IO.userError "invalid role trace"
  let root ← IO.ofExcept (ReplayJSON.parseRecords text)
  IO.ofExcept (check root s names loans log limit physical frame busy)

end Koto.Role.Recording
