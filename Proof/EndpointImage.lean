import Proof.Branch
import Proof.ReplayJSON

namespace Koto.EndpointImage
open Sequence Branch Lean

/-- Addresses met while following both source alternatives from an entry. -/
def addresses (g : Code) (pc : Nat) : Branch.Program → List Nat
  | .pure _ => [pc]
  | .seq _ p => pc :: (match g[pc]? with
    | some (.action _ dst) => addresses g dst p
    | _ => [])
  | .receive yes no => pc :: (match g[pc]? with
    | some (.receive y n) => addresses g y yes ++ addresses g n no
    | _ => [])

def covers (g : Code) (p : Branch.Program) : Bool :=
  let visited := addresses g 0 p
  (List.range g.length).all visited.contains

theorem covers_iff {g : Code} {p : Branch.Program} :
    covers g p = true ↔ ∀ pc < g.length, pc ∈ addresses g 0 p := by
  simp [covers]

private def value : Sequence.Value → Json
  | .unit => .null
  | .bool b => .bool b

/-- Independent wire encoding of a checked mathematical instruction. -/
def row : Instruction → Json
  | .ret v => .arr #[.str "return", value v]
  | .receive y n => .arr #[.str "branch", toJson y, toJson n]
  | .action (.send v) dst => .arr #[.str "send", value v, toJson dst]
  | .action (.recv t) dst => .arr #[.str "recv", .str (if t = .unit then "Unit" else "Bool"), toJson dst]
  | .action .close dst => .arr #[.str "close", toJson dst]
  | .action (.release r) dst => .arr #[.str "release", toJson r.name, toJson dst]

/-- The companion pins both the local source bytes and the graph actually read. -/
def matchesImage (witness : ByteArray) (g : Code) (input : Json) : Bool :=
  match input with
  | .arr #[.str "koto/ir/1", .str src, .arr code] =>
    src.toUTF8 == witness && code == (g.map row).toArray
  | _ => false

def checkSource (witness : ByteArray) (path : String) : IO Unit := do
  unless (← IO.FS.readBinFile path) == witness do
    throw <| IO.userError "source file differs from the proved endpoint source"

def parse (text : String) : Except String Json := ReplayJSON.parse text

def replay (witness : ByteArray) (g : Code) (args : List String) : IO UInt32 := do
  let (path, source?) ← match args with
    | [path] => pure (path, none)
    | [path, source] => pure (path, some source)
    | _ => throw <| IO.userError "supply a .kir image and optionally its .koto source"
  let input ← IO.ofExcept (parse (← IO.FS.readFile path))
  unless matchesImage witness g input do
    throw <| IO.userError "IR image differs from the proved source or control graph"
  if let some source := source? then
    checkSource witness source
  IO.println "verified endpoint IR"
  return 0

end Koto.EndpointImage
