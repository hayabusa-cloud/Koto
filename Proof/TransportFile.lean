import Proof.Artifact
import Proof.TransportCapacity
import Proof.PortHistory

namespace Koto.Port.Transport
open Lean (Json toJson)

private def command (tag : String) (args : List Nat) : Json :=
  Json.arr ((toJson tag :: args.map toJson).toArray)

def encode : Event → Json
  | .call r => command "call" [r]
  | .retry a => command "retry" [a]
  | .arrive a p => command "arrive" [a,p.edge,p.value]
  | .drop a => command "drop" [a]
  | .settle a => command "settle" [a]
  | .switch keep => command "switch" keep

def report (s : State) : Json :=
  Json.mkObj [
    ("route",toJson s.route), ("copies",toJson s.copies.length),
    ("peak_loans",toJson s.peak), ("required_owners",toJson (owners s)),
    ("loans",toJson (s.loans.map fun (a,r) => Json.mkObj
      [("copy",toJson a),("owner",toJson r)])),
    ("in_transit",toJson s.pending),
    ("ready",toJson (s.seen.filterMap fun p =>
      if p.edge ∈ s.consumed then none else some p.edge)),
    ("consumed",toJson s.consumed.length)]

def proposal (plan : Schedule) (rows : List Cut.Row) (es : List Event) (roles : List Nat) :
    Option (State × List Event × State) := do
  let s ← replay plan rows es
  let p ← program plan rows
  let (fs,t) ← Capacity.resume p s roles
  return (s,fs,t)

theorem proposal_exact {plan : Schedule} {rows : List Cut.Row} {es fs : List Event}
    {roles : List Nat} {s t : State} (ok : proposal plan rows es roles = some (s,fs,t)) :
    replay plan rows es = some s ∧ ∃ p, program plan rows = some p ∧
      run p s fs = some t ∧ fs.filterMap observe = roles ∧ t.loans = s.loans ∧
      t.peak = Capacity.minimum p s t.pc ∧
      ∀ gs u, run p s gs = some u → u.pc = t.pc → u.loans = s.loans → t.peak ≤ u.peak := by
  simp only [proposal,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,old,p,linked,⟨bs,b⟩,next,eq⟩ := ok
  cases eq
  refine ⟨old,p,linked,Capacity.resume_optimal (past := es) ?_ next⟩
  simp only [replay,linked,Option.bind_some,bind,Option.bind_eq_some_iff] at old
  obtain ⟨_,path,_,_,eq⟩ := old
  cases eq
  exact path

def exportReport (plan : Schedule) (rows : List Cut.Row) (es : List Event) (roles : List Nat)
    (verify : Option Json → List String → IO Unit) (args : List String) : IO Unit := do
  let network :: history :: rest := args | throw (IO.userError "expected manifest and calls")
  verify (some (toJson (es.map encode))) [network,history]
  let some (s,fs,t) := proposal plan rows es roles | throw (IO.userError "transport replay failed")
  let mut result := report s
  unless roles.isEmpty do
    result := result.setObjVal! "continuation" (Json.mkObj [
      ("events",toJson (fs.map encode)), ("positions",toJson t.pc), ("minimum_peak_loans",toJson t.peak)])
  let text := result.compress
  match rest with
  | [] => IO.println text
  | [path] => Koto.Artifact.writeText path text
  | _ => throw (IO.userError "expected at most one report path")

end Koto.Port.Transport
