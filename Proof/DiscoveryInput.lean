import Proof.DiscoveryRollout
import Proof.ReplayJSON

/-! Read the two files that determine one applied handoff. A join names
    its kind in the policy. The linked pair supplies the original host. -/
namespace Koto.Discovery

structure HandoffInput where
  client : String
  policy : Policy
  changes : List Event
  proposed : List Event
  planDigest : String
  applied : List Event
  deriving DecidableEq

namespace HandoffInput
open Lean (Json)

private def parseJSON (bytes : ByteArray) : Except String Json := do
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8 in handoff input"
  ReplayJSON.parseRecords text

private def optionalList (row : Json) (key : String) : Except String (List Json) := do
  match row.getObjValD key with
  | .null => return []
  | value => return (← value.getArr?).toList

private def alternatives (row : Json) : Except String (List String) := do
  (← optionalList row "accepts").mapM Json.getStr?

private def readKind (row : Json) : Except String Kind := do
  let keep ← match ← row.getObjValAs? String "leave" with
    | "spare" => pure true
    | "retire" => pure false
    | _ => throw "expected spare or retire"
  return ⟨← row.getObjValAs? String "name", ← alternatives row, keep⟩

private def readEvent (kinds : List Kind) (row : Json) : Except String Event := do
  let id ← row.getObjValAs? String "id"
  let generation ← row.getObjValAs? Nat "generation"
  let change ← match ← row.getObjValAs? String "op", row.getObjValD "kind" with
    | "join", .str name =>
      let some kind := kinds.find? (·.name == name) | throw s!"undeclared kind {name}"
      pure (Change.join kind)
    | "leave", .null | "leave", .str "" => pure Change.leave
    | "retire", .null | "retire", .str "" => pure Change.retire
    | _, _ => throw s!"invalid change for {id}"
  return ⟨id, generation, change⟩

private def readEvents (kinds : List Kind) (file : Json) (key : String) : Except String (List Event) := do
  (← (← file.getObjVal? key).getArr?).toList.mapM (readEvent kinds)

private def readBase (format host : String) (request log : ByteArray) :
    Except String (HandoffInput × Json) := do
  let source ← parseJSON request
  let visible ← parseJSON log
  unless (← source.getObjValAs? String "format") = "koto/discovery/1" do
    throw "expected koto/discovery/1"
  unless (← visible.getObjValAs? String "format") = format do
    throw s!"expected {format}"
  let kinds ← (← optionalList source "kinds").mapM readKind
  let events := readEvents kinds
  return (⟨← source.getObjValAs? String "request", ⟨host, ← alternatives source, kinds⟩,
    ← events source "events", ← events source "handoff",
    ← visible.getObjValAs? String "plan_sha256", ← events visible "events"⟩, visible)

def read (host : String) (request log : ByteArray) : Except String HandoffInput := do
  return (← readBase "koto/applied/1" host request log).1

/-- Return the decoded value only when it agrees with the certificate. -/
def check (expected : HandoffInput) (request log : ByteArray) : Except String HandoffInput :=
  match read expected.policy.host request log with
  | .error msg => .error msg
  | .ok data =>
    if data = expected then .ok data
    else .error "handoff input differs from the certified policy or events"

theorem check_iff {expected actual : HandoffInput} {request log} :
    expected.check request log = .ok actual ↔
      read expected.policy.host request log = .ok actual ∧ actual = expected := by
  unfold check
  cases parsed : read expected.policy.host request log with
  | error e => simp
  | ok input =>
    by_cases same : input = expected
    · simp [same, eq_comm]
    · simp [same]
      exact fun eq h => same (eq.trans h)

end HandoffInput

structure RolloutInput where
  base : HandoffInput
  plans : List Rollout.Gate
  commits : List Event
  deriving DecidableEq

namespace RolloutInput

def read (host : String) (request log : ByteArray) : Except String RolloutInput := do
  let (base, file) ← HandoffInput.readBase "koto/rollout/1" host request log
  let events := HandoffInput.readEvents base.policy.kinds
  let plans ← (← (← file.getObjVal? "plans").getArr?).toList.mapM fun g => do
    return Rollout.Gate.mk (← events g "wait_for") (← events g "hold")
  return ⟨base, plans, ← events file "commits"⟩

def check (expected : RolloutInput) (request log : ByteArray) : Except String RolloutInput :=
  match read expected.base.policy.host request log with
  | .error msg => .error msg
  | .ok data =>
    if data = expected then .ok data
    else .error "rollout input differs from the certified history, plans or commits"

theorem check_iff {expected actual : RolloutInput} {request log} :
    expected.check request log = .ok actual ↔
      read expected.base.policy.host request log = .ok actual ∧ actual = expected := by
  unfold check
  cases parsed : read expected.base.policy.host request log with
  | error e => simp
  | ok input =>
    by_cases same : input = expected
    · simp [same, eq_comm]
    · simp [same]
      exact fun eq h => same (eq.trans h)

/-- The same history may admit different sets of snapshot choices.
    Bind the receipt table to its declared set using full event identities. -/
def sources (input : RolloutInput) (log : ByteArray) : Except String (List Event) := do
  let file ← HandoffInput.parseJSON log
  (← HandoffInput.optionalList file "snapshot_sources").mapM (HandoffInput.readEvent input.base.policy.kinds)

def checkSources (input : RolloutInput) (log : ByteArray) (expected : List Event) : Except String Unit :=
  match input.sources log with
  | .error msg => .error msg
  | .ok actual =>
    if actual = expected then .ok ()
    else .error "rollout snapshot sources differ from the certified receipt table"

theorem sources_iff {input : RolloutInput} {log expected} :
    input.checkSources log expected = .ok () ↔ input.sources log = .ok expected := by
  unfold checkSources
  cases input.sources log with
  | error msg => simp
  | ok actual => by_cases h : actual = expected <;> simp [h]

end RolloutInput
end Koto.Discovery
