import Proof.Artifact
import Proof.RoleGrowthRouteImage
import Proof.RoleGrowthTransfer

/-! The two manifests may have different sites and edges. The role
    positions and their growing body are certified once. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Route
open Lean

variable {names : List String} {entry target : Nat} {rows destinations : Rows}

def transferImage (g : Growth (Fin names.length)) (before : Valid names entry rows)
    (after : Valid names target destinations) : Json :=
  let old := graph before
  let reached := old.future ⟨entry,before.1⟩
  let b := retain (graph after) g (lookup after) ⟨target,after.1⟩
  let sites := (List.finRange rows.length).map fun i =>
    if i ∈ reached then
      let a := retain old g (lookup before) i
      Json.mkObj [("retain",toJson (alphabet a)),("additional",toJson (alphabet (Phase.extra a b))),
        ("prepared",toJson (alphabet (Nat.lcm a b)))]
    else Json.null
  Json.mkObj [("format",toJson "koto/transfer/1"),("from",toJson entry),("to",toJson target),
    ("required",toJson (alphabet b)),("sites",toJson sites)]

def replayTransfer (input previous policy : ByteArray) (names : List String) (s : Source)
    (g : Growth (Fin names.length)) (_ : Certified s g)
    (entry : Nat) (rows : Rows) (before : Valid names entry rows)
    (target : Nat) (destinations : Rows) (after : Valid names target destinations)
    (_ : Transfer names.length s.raw (graph before) (lookup before) (graph after) (lookup after)
      ⟨target,after.1⟩ (retain (graph before) g (lookup before))
      (retain (graph after) g (lookup after) ⟨target,after.1⟩))
    (args : List String) : IO UInt32 := do
  let [source,old,current,output] := args |
    throw <| IO.userError "supply the source, previous routes, new routes and output paths"
  checkInputs source old input previous names s entry rows
  checkPolicy current policy target destinations
  Koto.Artifact.writeText output ((transferImage g before after).compress ++ "\n")
  return 0

end Koto.RecursiveFunctions.Usage.Roles.Growth.Route
