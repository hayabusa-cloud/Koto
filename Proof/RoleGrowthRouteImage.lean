import Proof.Artifact
import Proof.RoleGrowthRoutes

/-! Read a finite policy separately from the role body. A null binding
    reuses the source names. Edges and the entry are site indices. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Route
open Lean

abbrev Rows := List (Option (List String) × List Nat)

def Valid (names : List String) (entry : Nat) (rows : Rows) :=
  entry < rows.length ∧ ∀ row ∈ rows,
    (row.1.getD names).length = names.length ∧ ∀ i ∈ row.2, i < rows.length

instance (names : List String) (entry : Nat) (rows : Rows) : Decidable (Valid names entry rows) := by
  unfold Valid
  infer_instance

variable {names : List String} {entry : Nat} {rows : Rows}

def graph (ok : Valid names entry rows) : Phase.Routes (Fin rows.length) :=
  ⟨⟨List.finRange _,List.mem_finRange⟩,fun i => rows[i.val].2.attach.map fun j =>
    ⟨j.val,(ok.2 _ (List.getElem_mem ..)).2 _ j.property⟩⟩

def lookup (ok : Valid names entry rows) (i : Fin rows.length) : Fin names.length → String :=
  naming (rows[i.val].1.getD names) (ok.2 _ (List.getElem_mem ..)).1

theorem edge (ok : Valid names entry rows) (x y : Fin rows.length) :
    y ∈ (graph ok).next x ↔ y.val ∈ rows[x.val].2 := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact i.property
  · intro h
    exact List.mem_map.mpr ⟨⟨_,h⟩,List.mem_attach ..,Fin.ext rfl⟩

def image (g : Growth (Fin names.length)) (ok : Valid names entry rows) : Json :=
  let sites := (List.finRange rows.length).map fun i =>
    let plan := g.map (lookup ok i)
    let count := retain (graph ok) g (lookup ok) i
    Json.mkObj (("next",toJson rows[i.val].2) :: ("retain",toJson (alphabet count)) :: fields plan)
  Json.mkObj [("format",toJson "koto/retention/1"),("entry",toJson entry),("sites",toJson sites)]

def checkPolicy (manifest : String) (policy : ByteArray) (entry : Nat) (rows : Rows) : IO Unit :=
  Identity.checkInput manifest policy (.arr #[.str "koto/routes/1",toJson entry,toJson rows])
    "routes differ from the certified policy"

def checkInputs (source manifest : String) (input policy : ByteArray) (names : List String)
    (s : Source) (entry : Nat) (rows : Rows) : IO Unit := do
  checkSource source input names s
  checkPolicy manifest policy entry rows

def render (input policy : ByteArray) (names : List String) (s : Source) (g : Growth (Fin names.length))
    (_ : Certified s g) (entry : Nat) (rows : Rows) (ok : Valid names entry rows)
    (args : List String) : IO UInt32 := do
  let [source,manifest,output] := args | throw <| IO.userError "supply the source, routes and output paths"
  checkInputs source manifest input policy names s entry rows
  let ext := (System.FilePath.mk output).extension.getD ""
  if ext == "json" then
    Koto.Artifact.writeText output ((image g ok).compress ++ "\n")
  else
    let root : Fin rows.length := ⟨entry,ok.1⟩
    if retain (graph ok) g (lookup ok) root = 0 then
      throw <| IO.userError "a reachable installation requires the exact reply count"
    let m := calls (graph ok) g (lookup ok) root
    Koto.Artifact.writeBytes output (← IO.ofExcept (Resume.native ext m))
  return 0

end Koto.RecursiveFunctions.Usage.Roles.Growth.Route
