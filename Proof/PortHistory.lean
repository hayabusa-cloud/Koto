import Proof.PortCut

/-! Reopen a protocol history and recover the observations used by the
    kernel-checked runs. The progress count and the cause of a retry
    disappear only after classification. -/
namespace Koto.Port.Cut

open Lean (Json)

private def key (o : Json) : Except String Lifetime.Key := do
  return ⟨← o.getObjValAs? Nat "token", ← o.getObjValAs? Nat "generation"⟩

private def checkLoans (o : Json) (slots : List String) (s : Service) :
    Except String (List Lifetime.Key) := do
  let mut seen := []
  let requests ← match o.getObjValD "requests" with
    | .null => pure #[]
    | a => a.getArr?
  for req in requests do
    let q ← key req
    let names ← req.getObjValAs? (List String) "loans"
    let borrowed ← (s.loans q).mapM fun r => do
      let some slot := slots[r.name]? | throw "unknown loan slot"
      return slot
    unless q.token != 0 && q.generation != 0 && !seen.contains q && !names.isEmpty &&
        names == borrowed && decide names.Nodup do throw "request or loans differ"
    seen := q :: seen
  return seen

private def checkPoll (o : Json) (names : List String) (w : Nat) (ok : Bool)
    (value : Option Nat) (m : Mark) : Except String Unit := do
  let _ ← o.getObjValAs? Nat "progress"
  let control ← o.getObjValAs? String "control"
  match control with
  | "ok" | "wouldBlock" | "errMore" =>
    unless o.getObjValD "error" == Json.null do throw "unexpected poll error"
  | "fail" => let _ ← o.getObjValAs? Nat "error"
  | _ => throw "unknown poll control"
  let peer ← match o.getObjValD "peer" with
    | .null => pure none
    | .str "" => pure none
    | p => do
      let some i := names.idxOf? (← p.getStr?) | throw "unknown peer"
      pure (some i)
  let ticket := if m.ticket = 0 then Json.null else Lean.toJson m.ticket
  unless (← o.getObjValAs? Nat "worker") = w ∧ (control == "ok") = ok ∧
      o.getObjValD "value" == Lean.toJson value ∧ (← o.getObjValAs? String "op") = m.op ∧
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

private def checkRole (o : Json) (names slots : List String) (r : Row) : Except String Unit := do
  let requests ← checkLoans o slots r.service
  let events := (← (← o.getObjVal? "events").getArr?).toList
  unless events.length = r.service.log.length do throw "event count differs"
  let mut marks := r.marks
  for (item, e) in events.zip r.service.log do
    let kind ← item.getObjValAs? String "kind"
    match e with
    | .host h => checkHost item requests h
    | .move w owner =>
      unless kind = "move" ∧ (← item.getObjValAs? Nat "worker") = w ∧
          (← item.getObjValAs? Nat "owner") = owner do throw "worker move differs"
    | .poll w ok v =>
      let m :: ms := marks | throw "missing poll mark"
      unless kind = "poll" do throw "expected poll"
      checkPoll item names w ok v m
      marks := ms
  unless marks.isEmpty do throw "extra poll marks"

def checkFile (data : ByteArray) (names : List String) (manifest : String)
    (digests : List String) (slots : List (List String)) (rows : List Row) : Except String Unit := do
  let some text := String.fromUTF8? data | throw "invalid UTF-8 in protocol history"
  let root ← Json.parse text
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
    checkRole o names ss row

def replay (manifestBytes : ByteArray) (files : List Manifest.Input) (declared : List (List Nat))
    (callsBytes : ByteArray) (manifest : String) (digests : List String)
    (slots : List (List String)) (rows : List Row) (args : List String) : IO Unit := do
  let [network, history] := args | throw <| IO.userError "expected a manifest and a protocol history"
  Manifest.replay manifestBytes files declared [network]
  let actual ← IO.FS.readBinFile history
  unless actual == callsBytes do throw <| IO.userError "protocol history bytes differ"
  IO.ofExcept (checkFile actual (files.map Manifest.Input.name) manifest digests slots rows)

end Koto.Port.Cut
