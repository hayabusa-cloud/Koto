import Proof.PortCut

/-! Reopen a protocol history and recover the observations used by the
    kernel-checked runs. The progress count and the cause of a retry
    disappear only after classification. -/
namespace Koto.Port.Cut

open Lean (Json)

private def key (o : Json) : Except String Lifetime.Key := do
  return ⟨← o.getObjValAs? Nat "token", ← o.getObjValAs? Nat "generation"⟩

private def checkLoans (o : Json) (slots : List String) (loans : Lifetime.Loans) :
    Except String (List Lifetime.Key) := do
  let mut seen := []
  let requests ← match o.getObjValD "requests" with
    | .null => pure #[]
    | a => a.getArr?
  for req in requests do
    let q ← key req
    let names ← req.getObjValAs? (List String) "loans"
    let borrowed ← (loans q).mapM fun r => do
      let some slot := slots[r.name]? | throw "unknown loan slot"
      return slot
    unless q.token != 0 && q.generation != 0 && !seen.contains q && !names.isEmpty &&
        names == borrowed && decide names.Nodup do throw "request or loans differ"
    seen := q :: seen
  return seen

private def checkPoll (o : Json) (w : Nat) (ok : Bool) (value : Option Nat) : Except String Unit := do
  let _ ← o.getObjValAs? Nat "progress"
  let control ← o.getObjValAs? String "control"
  match control with
  | "ok" | "wouldBlock" | "errMore" =>
    unless o.getObjValD "error" == Json.null do throw "unexpected poll error"
  | "fail" => let _ ← o.getObjValAs? Nat "error"
  | _ => throw "unknown poll control"
  unless (← o.getObjValAs? Nat "worker") = w ∧ (control == "ok") = ok ∧
      o.getObjValD "value" == Lean.toJson value do throw "poll differs"

private def checkMark (o : Json) (names : List String) (m : Mark) : Except String Unit := do
  let peer ← match o.getObjValD "peer" with
    | .null => pure none
    | .str "" => pure none
    | p => do
      let some i := names.idxOf? (← p.getStr?) | throw "unknown peer"
      pure (some i)
  let ticket := if m.ticket = 0 then Json.null else Lean.toJson m.ticket
  unless (← o.getObjValAs? String "op") = m.op ∧
      peer = m.peer ∧ o.getObjValD "ticket" == ticket do throw "poll differs"

private def checkHost (o : Json) (requests : List Lifetime.Key) (e : Lifetime.Event) :
    Except String Unit := do
  let q ← key o
  unless q ∈ requests do throw "undeclared request"
  let reported ← match ← o.getObjValAs? String "kind" with
    | "admit" => pure (Lifetime.Event.admit q)
    | "cancel" => pure (.cancel q)
    | "result" => pure (.result q)
    | "cqe" => do pure (.cqe q (← o.getObjValAs? Bool "more"))
    | _ => throw "unexpected owner event"
  unless reported = e do throw "request event differs"

-- Local and linked histories classify the same events. Only a link has
-- the peer names and the ownership ticket prescribed at each poll.
private def checkLog (o : Json) (slots : List String) (loans : Lifetime.Loans) (log : List Event)
    (routing : Option (List String × List Mark)) : Except String Unit := do
  let requests ← checkLoans o slots loans
  let events := (← (← o.getObjVal? "events").getArr?).toList
  unless events.length = log.length do throw "event count differs"
  let mut pending := routing
  for (item, e) in events.zip log do
    let kind ← item.getObjValAs? String "kind"
    match e with
    | .host h => checkHost item requests h
    | .move w owner =>
      unless kind = "move" ∧ (← item.getObjValAs? Nat "worker") = w ∧
          (← item.getObjValAs? Nat "owner") = owner do throw "worker move differs"
    | .poll w ok v =>
      unless kind = "poll" do throw "expected poll"
      checkPoll item w ok v
      if let some (names, marks) := pending then
        let m :: ms := marks | throw "missing poll mark"
        checkMark item names m
        pending := some (names, ms)
  if let some (_, _ :: _) := pending then throw "extra poll marks"

private def parseHistory (data : ByteArray) : Except String Json := do
  let some text := String.fromUTF8? data | throw "invalid UTF-8 in protocol history"
  Json.parse text

private def readHistory (path : String) (expected : ByteArray) : IO ByteArray := do
  let actual ← IO.FS.readBinFile path
  unless actual == expected do throw <| IO.userError "protocol history bytes differ"
  return actual

def replayLocal (inputBytes historyBytes : ByteArray) (p : Interface) (slots : List String)
    (loans : Lifetime.Loans) (log : List Event) (credit : Option (List Nat))
    (args : List String) : IO Unit := do
  let [input, history] := args | throw <| IO.userError "expected a protocol and its history"
  unless (← IO.FS.readBinFile input) == inputBytes do throw <| IO.userError "protocol input bytes differ"
  let actual ← readHistory history historyBytes
  IO.ofExcept do
    let root ← parseHistory actual
    let limit : Option Nat ← Lean.fromJson? (root.getObjValD "max_noncommitting")
    unless credit == limit.map (List.replicate (remaining (erase (start p)))) do
      throw "protocol retry allowance differs"
    checkLog root slots loans log none

def checkFile (data : ByteArray) (names : List String) (manifest : String)
    (digests : List String) (slots : List (List String)) (rows : List Row)
    (transport : Option Json := none) : Except String Unit := do
  let root ← parseHistory data
  unless (root.getObjVal? "transport").toOption == transport do
    throw "transport observations differ"
  unless (← root.getObjValAs? String "format") = "koto/port-calls/1" ∧
      (← root.getObjValAs? String "manifest_sha256") = manifest do
    throw "protocol history or manifest digest differs"
  let roles := (← (← root.getObjVal? "roles").getArr?).toList
  unless [roles.length, digests.length, slots.length, rows.length].all (· == names.length) do
    throw "participant count differs"
  for o in roles, name in names, digest in digests, ss in slots, row in rows do
    unless (← o.getObjValAs? String "name") = name ∧
        (← o.getObjValAs? String "source_sha256") = digest do
      throw s!"program identity differs at {name}"
    checkLog o ss row.service.loans row.service.log (some (names, row.marks))

def replayWith (transport : Option Json) (manifestBytes : ByteArray) (files : List Manifest.Input) (declared : List (List Nat))
    (callsBytes : ByteArray) (manifest : String) (digests : List String)
    (slots : List (List String)) (rows : List Row) (args : List String) : IO Unit := do
  let [network, history] := args | throw <| IO.userError "expected a manifest and a protocol history"
  Manifest.replay manifestBytes files declared [network]
  let actual ← readHistory history callsBytes
  IO.ofExcept (checkFile actual (files.map Manifest.Input.name) manifest digests slots rows transport)

def replay := replayWith none

end Koto.Port.Cut
