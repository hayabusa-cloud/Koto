import Proof.CallWindow
import Lean.Data.Json

/-! Replay completed host polls without trusting the producer to identify a
    global occurrence, pair two calls, discard retries or choose a schedule. -/
namespace Koto.Link.CallHistory
open Sequence (Action Value Resource Ty)
open CallWindow (Window)

inductive Request where
  | send (peer : Nat) (value : Value)
  | recv (peer : Nat) (payload : Ty)
  | close
  | release (owner : Resource)
  deriving DecidableEq

def Request.action : Request → Action
  | .send _ v => .send v
  | .recv _ t => .recv t
  | .close => .close
  | .release r => .release r

def Request.answer : Request → Value → Option Port
  | .send peer v, .unit => some (.send peer v)
  | .recv peer t, v => if v.type = t then some (.recv peer v) else none
  | .close, .unit | .release _, .unit => some .localAction
  | _, _ => none

inductive Answer where
  | ok (value : Value)
  | wouldBlock | errMore

structure Poll where
  window : Window
  request : Request
  answer : Answer

structure Call where
  action : Action
  port : Port
  window : Window

/-- A control keeps the first entry and the exact request. Retrying on
    another worker has the same meaning as retrying on the original one. -/
def collect (previous : Nat) (pending : Option (Request × Nat)) :
    List Poll → Option (List Call)
  | [] => if pending.isNone then some [] else none
  | p :: ps => do
    guard (previous ≤ p.window.first ∧ p.window.first ≤ p.window.last)
    let first ← match pending with
      | none => some p.window.first
      | some (request, t) => if request = p.request then some t else none
    match p.answer with
    | .wouldBlock | .errMore => collect p.window.last (some (p.request, first)) ps
    | .ok v =>
      let port ← p.request.answer v
      let rest ← collect p.window.last none ps
      return ⟨p.request.action, port, ⟨first, p.window.last⟩⟩ :: rest

/-- A serial prefix of noncommitting polls of a single request. -/
inductive Retries (request : Request) : Nat → List Poll → Nat → Prop where
  | nil : Retries request t [] t
  | cons (same : p.request = request)
      (serial : before ≤ p.window.first ∧ p.window.first ≤ p.window.last)
      (control : p.answer = .wouldBlock ∨ p.answer = .errMore)
      (rest : Retries request p.window.last ps after_) :
      Retries request before (p :: ps) after_

theorem retries_keep_entry {q : Request} (h : Retries q before waits after_)
    (first : Nat) (tail : List Poll) :
    collect before (some (q, first)) (waits ++ tail) =
      collect after_ (some (q, first)) tail := by
  induction h with
  | nil => rfl
  | cons same serial control rest ih =>
    rcases control with h | h <;> simpa [collect, same, serial, h, guard] using ih

def replayCalls (start : Endpoint) : List Call → Option Endpoint
  | [] => some start
  | c :: cs => do
    let action ← match start.program with
      | .seq a _ => some a
      | .receive .. => some (.recv .bool)
      | .pure _ => none
    guard (c.action = action)
    let next ← tick start c.port
    replayCalls next cs

structure Record where
  result : Value
  calls : List Call

def Faithful {n : Nat} (s f : Network n) (word : List Event) (log : Nat → Record) : Prop :=
  ∀ r : Fin n, ((log r).calls.map Call.port = ports r word) ∧
    replayCalls (s r) (log r).calls = some (f r) ∧ (f r).program = .pure (log r).result

def windows (log : Nat → Record) : CallWindow.Rows := fun r => (log r).calls.map Call.window

def check {n : Nat} (s f : Network n) (word : List Event) (log : Nat → Record) : Bool :=
  decide (∀ r : Fin n, ((log r).calls.map Call.port = ports r word) ∧
    replayCalls (s r) (log r).calls = some (f r) ∧ (f r).program = .pure (log r).result) &&
  CallWindow.accepts n (fun i : Fin word.length => word[i]) (windows log)

def Explains {n : Nat} (s f : Network n) (word : List Event) (log : Nat → Record) : Prop :=
  let event := fun i : Fin word.length => word[i]
  Faithful s f word log ∧
      ∃ clock point, CallWindow.Binds n event (windows log) clock ∧
        CallWindow.Serial n event clock ∧ CallWindow.Fits event clock point ∧
        Run s ((CallWindow.ordered point).map event) f

/-- The checker characterizes returning executions of the linked source for
    the observations it reads. A clock need not be supplied in the log. -/
theorem check_iff {s f : Network n} {word : List Event} (ref : Run s word f) (log : Nat → Record) :
    check s f word log = true ↔ Explains s f word log := by
  unfold Explains
  have same : (List.finRange word.length).map (fun i => word[i]) = word := by
    apply List.ext_getElem <;> simp
  rw [check, Bool.and_eq_true, decide_eq_true_eq, CallWindow.accepts_iff _ _ (same ▸ ref)]
  rfl

open Lean (Json)

private def value : Json → Except String Value
  | .null => return .unit
  | .bool b => return .bool b
  | _ => throw "expected a Unit or Boolean value"

private def request (names : List String) : Json → Except String Request
  | .arr #[.str "send", .str peer, v] => do return .send (← role peer) (← value v)
  | .arr #[.str "recv", .str peer, .str "Bool"] => do return .recv (← role peer) .bool
  | .arr #[.str "recv", .str peer, .str "Unit"] => do return .recv (← role peer) .unit
  | .arr #[.str "close"] => return .close
  | .arr #[.str "release", .str "buffer", id] => do return .release ⟨.buffer, ← id.getNat?⟩
  | .arr #[.str "release", .str "fd", id] => do return .release ⟨.fd, ← id.getNat?⟩
  | _ => throw "unknown host request"
where
  role (s : String) : Except String Nat :=
    if s ∈ names then return names.idxOf s else throw s!"unknown peer {s}"

private def answer : Json → Except String Answer
  | .arr #[.str "wouldBlock"] => return .wouldBlock
  | .arr #[.str "errMore"] => return .errMore
  | .arr #[.str "ok", v] => return .ok (← value v)
  | _ => throw "expected a successful reply or an I/O control"

private def readPoll (names : List String) (raw : Json) : Except String Poll := do
  return ⟨⟨← raw.getObjValAs? Nat "enter", ← raw.getObjValAs? Nat "leave"⟩,
    ← request names (← raw.getObjVal? "request"), ← answer (← raw.getObjVal? "reply")⟩

private def readRole (names : List String) (id : String × String) (raw : Json) :
    Except String Record := do
  unless (← raw.getObjValAs? String "role") = id.1 &&
      (← raw.getObjValAs? String "source_sha256") = id.2 do
    throw s!"role name or installed source digest differs for {id.1}"
  let polls ← (← (← raw.getObjVal? "polls").getArr?).toList.mapM (readPoll names)
  let some calls := collect 0 none polls
    | throw s!"{id.1}: polls overlap, change a pending request, have a wrong reply or end pending"
  return ⟨← value (← raw.getObjVal? "result"), calls⟩

def roomInputs (n : Nat) (ids : List (String × String)) (raw : Json) : Except String (List Json) := do
  unless (← raw.getObjValAs? String "format") = "koto/calls/1" do throw "expected koto/calls/1"
  let rooms ← (← raw.getObjVal? "rooms").getArr?
  unless ids.length = n ∧ rooms.size > 0 do throw "expected a nonempty collection of linked rooms"
  return rooms.toList

def readRoom (ids : List (String × String)) (raw : Json) : Except String (Array Record) := do
  let roles ← raw.getArr?
  unless roles.size = ids.length do throw s!"expected {ids.length} roles"
  let names := ids.map Prod.fst
  return (← (ids.zip roles.toList).mapM fun (id, row) => readRole names id row).toArray

private def recordAt (rows : Array Record) (r : Nat) := rows[r]?.getD ⟨.unit, []⟩

private def mismatch {n : Nat} (s f : Network n) (word : List Event)
    (ids : List (String × String)) (rows : Array Record) : String := Id.run do
  let log := recordAt rows
  for r in List.finRange n do
    let calls := (log r).calls
    if calls.map Call.port != ports r word || replayCalls (s r) calls != some (f r) ||
        (f r).program != .pure (log r).result then
      return s!"{(ids[r.val]?).map Prod.fst |>.getD ""}: calls or return differ from the source projection"
  let event := fun i : Fin word.length => word[i]
  let clock := CallWindow.recover event (windows log)
  for i in List.finRange word.length do
    let w := CallWindow.joint event clock i
    if w.last < w.first then
      return s!"occurrence {i.val + 1}: first return {w.last} precedes last entry {w.first}"
  return "local call order disagrees with the source"

private def checkRooms {n : Nat} (s f : Network n) (word : List Event)
    (ids : List (String × String)) (number : Nat) : List Json → Except String Nat
  | [] => .ok number
  | raw :: rest =>
    match readRoom ids raw with
    | .error reason => .error s!"room {number}: {reason}"
    | .ok rows =>
      if check s f word (recordAt rows) then checkRooms s f word ids (number + 1) rest
      else .error s!"room {number}: {mismatch s f word ids rows}"

def readRooms {n : Nat} (s f : Network n) (word : List Event) (ids : List (String × String))
    (raw : Json) : Except String Nat :=
  (roomInputs n ids raw).bind (checkRooms s f word ids 0)

def ExplainedRoom {n : Nat} (s f : Network n) (word : List Event) (ids : List (String × String))
    (raw : Json) : Prop :=
  ∃ rows, readRoom ids raw = .ok rows ∧ Explains s f word (recordAt rows)

private theorem checkRooms_iff {s f : Network n} {word : List Event} (ref : Run s word f)
    (ids : List (String × String)) (inputs : List Json) (number count : Nat) :
    checkRooms s f word ids number inputs = .ok count ↔
      number + inputs.length = count ∧ ∀ raw ∈ inputs, ExplainedRoom s f word ids raw := by
  induction inputs generalizing number with
  | nil => simp [checkRooms]
  | cons raw rest ih =>
    cases read : readRoom ids raw with
    | error e => simp [checkRooms, read, ExplainedRoom]
    | ok rows =>
      cases pass : check s f word (recordAt rows) with
      | false =>
        have reject : ¬ Explains s f word (recordAt rows) := fun h => by
          simpa [pass] using (check_iff ref _).mpr h
        simp [checkRooms, read, pass, ExplainedRoom, reject]
      | true =>
        have good := (check_iff ref _).mp pass
        simp [checkRooms, read, pass, ih, ExplainedRoom, good, Nat.add_right_comm] <;> omega

/-- Acceptance of the parsed file accounts for every supplied room. -/
theorem readRooms_iff {s f : Network n} {word : List Event} (ref : Run s word f)
    (ids : List (String × String)) (raw : Json) (count : Nat) :
    readRooms s f word ids raw = .ok count ↔ ∃ rooms, roomInputs n ids raw = .ok rooms ∧
      rooms.length = count ∧ ∀ room ∈ rooms, ExplainedRoom s f word ids room := by
  cases parsed : roomInputs n ids raw with
  | error e => simp [readRooms, parsed, Except.bind]
  | ok rooms => simp [readRooms, parsed, Except.bind, checkRooms_iff ref]

def replay {n : Nat} (s f : Network n) (word : List Event) (ids : List (String × String))
    (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "supply one host call history"
  let input ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let rooms ← IO.ofExcept (readRooms s f word ids input)
  IO.println s!"verified host calls for {rooms} rooms"
  return 0

end Koto.Link.CallHistory
