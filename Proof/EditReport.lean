import Proof.SurfaceProposal
import Proof.Artifact
import Lean.Data.Json

/-! A machine-readable explanation of the checked edit. Events here are
    hypothetical inputs to the branch model, never owner receipts. -/
namespace Koto.EditReport

open Lean Sequence

private def ty : Ty → String
  | .unit => "Unit"
  | .bool => "Bool"

private def value : Value → Json
  | .unit => .null
  | .bool b => .bool b

private def session : Session → String
  | .end => "end"
  | .send t s => "!" ++ ty t ++ "." ++ session s
  | .recv t s => "?" ++ ty t ++ "." ++ session s

private def contract (names : List String) (r : Result) : Json :=
  Json.mkObj [("return",toJson (ty r.type)),("session",toJson (r.state.session.map session)),
    ("owned",toJson (r.state.owned.map fun x => names[x.name]?))]

private def action (names : List String) : Action → Json
  | .send x => Json.mkObj [("send",value x)]
  | .recv t => Json.mkObj [("recv",toJson (ty t))]
  | .release x => Json.mkObj [("release",toJson names[x.name]?)]
  | .close => .str "close"

private def frontier (names : List String) : HandlerCut.Frontier → Json
  | .offered a => action names a
  | .returned x => Json.mkObj [("return",value x)]

private def host (kind : String) (k : Lifetime.Key) (extra : List (String × Json) := []) :=
  Json.mkObj ([("kind",.str kind),("token",toJson k.token),("generation",toJson k.generation)] ++ extra)

private def event (names : List String) : BranchExecution.Event → Json
  | .host (.cqe k more) => host "cqe" k [("more",.bool more)]
  | .host (.admit k) => host "admit" k
  | .host (.cancel k) => host "cancel" k
  | .host (.result k) => host "result" k
  | .host (.release x) => action names (.release x)
  | .poll a r =>
    let payload := match a with
      | .recv .bool => [("value",Json.bool r.value)]
      | _ => []
    Json.mkObj ([("kind",.str "poll"),("action",action names a),
      ("progress",toJson r.observation.progress),("control",.str (match r.observation.control with
        | .ok => "ok" | .wouldBlock => "wouldBlock" | .errMore => "errMore"
        | .fail n => "fail " ++ toString n))] ++ payload)

def report (names : List String) (expected : Result) : Surface.Decision → Json
  | .keep => Json.mkObj [("accepted",.bool true)]
  | .invalid => Json.mkObj [("accepted",.bool false),("reason",.str "invalid")]
  | .contract actual => Json.mkObj [("accepted",.bool false),("reason",.str "contract"),
      ("original",contract names expected),("proposed",contract names actual)]
  | .change w => Json.mkObj [("accepted",.bool false),("reason",.str "behavior"),
      ("events",toJson (w.events.map (event names))),("original",frontier names w.original),
      ("proposed",frontier names w.proposed)]

def replay (edit : Json) (args : List String) : IO UInt32 := do
  let result := (Json.mkObj [("edit",edit)]).compress
  match args with
  | [] => IO.println result
  | [path] => Koto.Artifact.writeText path result
  | _ => throw <| IO.userError "supply at most one output file"
  return 0

end Koto.EditReport
