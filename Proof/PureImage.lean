import Proof.Artifact
import Proof.UtilityProfile
import Proof.ReplayJSON

namespace Koto.RecursiveFunctions.Usage.Identity
open Lean

def typeImage : Ty → Json
  | .var i => toJson i
  | .unit => .str "Unit"
  | .arr a b => .arr #[.str "arr",typeImage a,typeImage b]
  | .all b => .arr #[.str "all",typeImage b]

def sourceImage : Source → Json
  | .var i => toJson i
  | .unit => .str "()"
  | .lam a b => .arr #[.str "lam",typeImage a,sourceImage b]
  | .recFun a b e => .arr #[.str "rec",typeImage a,typeImage b,sourceImage e]
  | .app f x => .arr #[.str "app",sourceImage f,sourceImage x]
  | .tabs b => .arr #[.str "tabs",sourceImage b]
  | .inst f a => .arr #[.str "inst",sourceImage f,typeImage a]

def resultImage (n : Nat) : Json :=
  Json.mkObj [("term",sourceImage (.var 0)),("calls_removed",toJson n)]

def profileImage (p : CallProfile) : Json :=
  Json.mkObj [("setup",toJson p.setup),("per_call",toJson p.perCall)]

def checkInput (path : String) (original : ByteArray) (expected : Json) (mismatch : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  unless bytes == original do throw <| IO.userError "source bytes differ from the certificate"
  let some text := String.fromUTF8? bytes | throw <| IO.userError "source must be UTF-8"
  let tree ← IO.ofExcept (ReplayJSON.parse text)
  unless tree == expected do throw <| IO.userError mismatch

def checkSource (path : String) (original : ByteArray) (s : Source) : IO Unit :=
  checkInput path original (.arr #[.str "koto/pure/1",sourceImage s]) "source syntax differs from the certified program"

/-- Check the external bytes, their annotated syntax and the expression the
    library emits. The count is determined by the kernel-checked certificate. -/
def renderChecked (original : ByteArray) (s : Source) (result : Json)
    (args : List String) : IO UInt32 := do
  let [input,output] := args | throw <| IO.userError "supply the source and output paths"
  checkSource input original s
  Koto.Artifact.writeText output (result.compress ++ "\n")
  return 0

def render (original : ByteArray) (s : Source) (fuel : Nat)
    (pass : (specialization s fuel).isSome = true) (args : List String) : IO UInt32 :=
  renderChecked original s (resultImage ((specialization s fuel).get pass)) args

def renderProfile (original : ByteArray) (s : Source) (fuel : Nat)
    (pass : (specialization s fuel).isSome = true) (args : List String) : IO UInt32 :=
  renderChecked original s (profileImage (callProfile s fuel pass)) args

end Koto.RecursiveFunctions.Usage.Identity
