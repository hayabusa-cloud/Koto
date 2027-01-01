import Proof.PortExchange
import Proof.ReplayJSON

/-! Reopen a protocol history and recover the observations used by the
    kernel-checked runs. The progress count and the cause of a retry
    disappear only after classification. -/
namespace Koto.Port.Cut

open Lean (Json)

/-- A blocked poll keeps the same instruction, including its exchange.
    A committed local action consumes a position whose tag is absent. -/
def afterAttempt (word : List (Option Nat)) (r : Reply) :=
  if r.1 then word.tail else word

/-- Every poll consumes a mark. Only a commit consumes a plan entry. -/
private theorem positions_after {es ms rs} (h : agrees es ms rs) :
    ms.length = rs.length ∧ ∀ word : List (Option Nat),
      rs.foldl afterAttempt word = word.drop (commits ms rs).length := by
  induction rs generalizing es ms with
  | nil => cases ms <;> simp [agrees, commits] at *
  | cons r rs ih =>
    obtain ⟨ok,v⟩ := r
    cases ms with
    | nil => cases es <;> simp [agrees] at h
    | cons m ms =>
      cases es with
      | nil => simp [agrees] at h
      | cons e es =>
        cases ok <;> simp [agrees] at h
        · exact ⟨congrArg Nat.succ (ih h.2).1, (ih h.2).2⟩
        · exact ⟨congrArg Nat.succ (ih h.2).1, fun word =>
            ((ih h.2).2 word.tail).trans List.drop_tail⟩

/-- On any aligned prefix, replaying the attempts leaves the same suffix
    as indexing by the committed position in the cut. -/
theorem afterAttempts {es ms rs} (h : agrees es ms rs) (word : List (Option Nat)) :
    rs.foldl afterAttempt word = word.drop (commits ms rs).length :=
  (positions_after h).2 word

/-- A segment of one decoded history. The cursor retains the worker,
    registers, resources and loan ledger across segment boundaries. -/
def Segment (l : Lifetime.Loans) (c : Cursor) (budget : List Nat) (es : List Entry)
    (xs : List Event) (ms : List Mark) (d : Cursor) (residual : List Nat) : Prop :=
  run l c xs = some d ∧ meter budget ((attempts xs).map Prod.fst) = some residual ∧
    agrees es ms (attempts xs)

private theorem meter_append (b : List Nat) (xs ys : List Bool) :
    meter b (xs ++ ys) = (meter b xs).bind (fun r => meter r ys) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, meter]
    cases spend b x with
    | none => rfl
    | some r => exact ih r

private theorem agrees_append {ms : List Mark} {rs : List Reply} (paired : ms.length = rs.length)
    (es : List Entry) (ns : List Mark) (ss : List Reply) :
    agrees es (ms ++ ns) (rs ++ ss) =
      (agrees es ms rs && agrees (es.drop (commits ms rs).length) ns ss) := by
  induction rs generalizing ms es with
  | nil =>
    have : ms = [] := by simpa using paired
    simp [this, agrees, commits]
  | cons r rs ih =>
    cases ms with
    | nil => simp at paired
    | cons m ms =>
      have h : ms.length = rs.length := by simpa using paired
      cases es with
      | nil => simp [agrees]
      | cons e es =>
        obtain ⟨ok,v⟩ := r
        cases ok <;> simp [agrees, ih h, commits, Bool.and_assoc]

/-- Split at any event boundary with one mark per poll in the prefix.
    A failed prefix cannot be repaired by appending events. A retry spends
    credit but leaves the current plan entry for the next attempt. -/
theorem segment_append {xs : List Event} {ms : List Mark}
    (paired : ms.length = (attempts xs).length) (l : Lifetime.Loans) (c d : Cursor)
    (b r : List Nat) (es : List Entry) (ys : List Event) (ns : List Mark) :
    Segment l c b es (xs ++ ys) (ms ++ ns) d r ↔
    ∃ mid credit, Segment l c b es xs ms mid credit ∧
      Segment l mid credit (es.drop (commits ms (attempts xs)).length) ys ns d r := by
  have polls : attempts (xs ++ ys) = attempts xs ++ attempts ys := by
    simp [attempts]
  simp only [Segment, Port.append, polls, List.map_append, meter_append, Option.bind_eq_some_iff,
    agrees_append paired, Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨mid,h₁,h₂⟩,⟨credit,p₁,p₂⟩,a₁,a₂⟩
    exact ⟨mid,credit,⟨h₁,p₁,a₁⟩,h₂,p₂,a₂⟩
  · rintro ⟨mid,credit,⟨h₁,p₁,a₁⟩,h₂,p₂,a₂⟩
    exact ⟨⟨mid,h₁,h₂⟩,⟨credit,p₁,p₂⟩,a₁,a₂⟩

/-- Any event boundary in a certified row determines its own split of
    the marks. The second segment inherits the ledger and remaining credit. -/
theorem Row.split {row : Row} {p limit es} (h : row.aligned p limit es)
    {xs ys : List Event} (events : row.service.log = xs ++ ys) :
    let ms := row.marks.take (attempts xs).length
    let ns := row.marks.drop (attempts xs).length
    ∃ mid credit,
      Segment row.service.loans (start p) row.service.budget es xs ms mid credit ∧
      Segment row.service.loans mid credit (es.drop (commits ms (attempts xs)).length)
        ys ns row.service.final row.service.residual := by
  simp only [Row.aligned, Bool.and_eq_true_iff, beq_iff_eq] at h
  have paired : (row.marks.take (attempts xs).length).length = (attempts xs).length := by
    simp [List.length_take, (positions_after h.2).1, events, attempts]
  apply (segment_append paired ..).mp
  rw [← events, List.take_append_drop, ← h.1.1]
  exact ⟨row.service.observed,row.service.paid,h.2⟩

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
    (routing : Option (List String × List Mark)) (word : List (Option Nat) := []) :
    Except String Unit := do
  let requests ← checkLoans o slots loans
  let events := (← (← o.getObjVal? "events").getArr?).toList
  unless events.length = log.length do throw "event count differs"
  let mut pending := routing
  let mut tags := word
  for (item, e) in events.zip log do
    let kind ← item.getObjValAs? String "kind"
    if item.getObjValD "exchange" != Json.null then
      let tag ← item.getObjValAs? Nat "exchange"
      unless kind == "poll" && tags.head?.join == some tag do
        throw "poll exchange differs"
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
        tags := afterAttempt tags (ok,v)
        pending := some (names, ms)
  if let some (_, _ :: _) := pending then throw "extra poll marks"

private def parseHistory (data : ByteArray) : Except String Json := do
  let some text := String.fromUTF8? data | throw "invalid UTF-8 in protocol history"
  ReplayJSON.parseRecords text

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
    (transport : Option Json := none) (plan : List Beat := []) : Except String Unit := do
  let root ← parseHistory data
  unless (root.getObjVal? "transport").toOption == transport do
    throw "transport observations differ"
  unless (← root.getObjValAs? String "format") = "koto/port-calls/1" ∧
      (← root.getObjValAs? String "manifest_sha256") = manifest do
    throw "protocol history or manifest digest differs"
  let roles := (← (← root.getObjVal? "roles").getArr?).toList
  unless [roles.length, digests.length, slots.length, rows.length].all (· == names.length) do
    throw "participant count differs"
  for o in roles, name in names, digest in digests, ss in slots, row in rows, i in [:roles.length] do
    unless (← o.getObjValAs? String "name") = name ∧
        (← o.getObjValAs? String "source_sha256") = digest do
      throw s!"program identity differs at {name}"
    checkLog o ss row.service.loans row.service.log (some (names, row.marks))
      (Target.exchanges i 0 plan)

def replayWith (transport : Option Json) (manifestBytes : ByteArray) (files : List Manifest.Input) (declared : List (List Nat))
    (callsBytes : ByteArray) (manifest : String) (digests : List String)
    (slots : List (List String)) (rows : List Row) (plan : List Beat := [])
    (args : List String) : IO Unit := do
  let [network, history] := args | throw <| IO.userError "expected a manifest and a protocol history"
  Manifest.replay manifestBytes files declared [network]
  let actual ← readHistory history callsBytes
  IO.ofExcept (checkFile actual (files.map Manifest.Input.name) manifest digests slots rows transport plan)

def replay := @replayWith none

end Koto.Port.Cut
