import Proof.Artifact
import Proof.RoleGrowthReuse
import Proof.RoleGrowthRouteImage

/-! Rebind an external module using only the retained report, the
    primitive word at the site and one offset per import. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Route
open Lean
open Koto.UtilityBinding (Layout)

/-- A candidate for accepts_of_cover. The certificate checks entry and
    closure separately. No graph search algorithm is trusted. -/
def cover [DecidableEq Q] (r : Phase.Routes Q) (start : Q) : List Q :=
  (List.range r.sites.values.length).foldl
    (fun xs _ => (xs ++ xs.flatMap r.next).eraseDups) [start]

def installation {names : List String} {entry : Nat} {rows : Rows}
    (g : Growth (Fin names.length)) (ok : Valid names entry rows) (l : Layout) : Json :=
  let r := graph ok
  let reached := r.future ⟨entry,ok.1⟩
  let sites := (List.finRange rows.length).map fun i =>
    if i ∈ reached then
      let plan := g.map (lookup ok i)
      Json.mkObj [("next",toJson rows[i.val].2),("retain",toJson (retain r g (lookup ok) i)),
        ("roles",toJson (Resume.roles plan))]
    else Json.null
  Json.mkObj [("format",toJson "koto/installation/1"),("entry",toJson entry),
    ("calls",toJson l.calls),("divisor",toJson l.divisor),("offsets",toJson l.first),
    ("sites",toJson sites)]

def replay (input policy : ByteArray) (names : List String) (s : Source) (g : Growth (Fin names.length))
    (_ : Certified s g) (entry : Nat) (rows : Rows) (ok : Valid names entry rows)
    (expected : ByteArray) (code : Nat × List Nat) (_ : UtilityBytes.read expected = some code)
    (_ : Accepts (graph ok) g (lookup ok) ⟨entry,ok.1⟩ (Layout.scan code.1 code.2))
    (args : List String) : IO UInt32 := do
  let [source,manifest,wasm,output] := args |
    throw <| IO.userError "supply the source, routes, module and output paths"
  checkInputs source manifest input policy names s entry rows
  unless (← IO.FS.readBinFile wasm) == expected do
    throw <| IO.userError "module bytes differ from the certificate"
  let report := installation g ok (Layout.scan code.1 code.2)
  Koto.Artifact.writeText output (report.compress ++ "\n")
  return 0

end Koto.RecursiveFunctions.Usage.Roles.Growth.Route
