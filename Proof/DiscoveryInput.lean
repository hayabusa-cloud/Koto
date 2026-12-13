import Proof.Discovery
import Lean.Data.Json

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
  Json.parse text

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

def read (host : String) (request log : ByteArray) : Except String HandoffInput := do
  let source ← parseJSON request
  let visible ← parseJSON log
  unless (← source.getObjValAs? String "format") = "koto/discovery/1" do
    throw "expected koto/discovery/1"
  unless (← visible.getObjValAs? String "format") = "koto/applied/1" do
    throw "expected koto/applied/1"
  let kinds ← (← optionalList source "kinds").mapM readKind
  let events := fun (file : Json) (key : String) => do
    (← (← file.getObjVal? key).getArr?).toList.mapM (readEvent kinds)
  return ⟨← source.getObjValAs? String "request", ⟨host, ← alternatives source, kinds⟩,
    ← events source "events", ← events source "handoff",
    ← visible.getObjValAs? String "plan_sha256", ← events visible "events"⟩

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
end Koto.Discovery
