import Proof.PortDirect
import Proof.WasmBinary

/-! Callers inspect one offer and commit it once. The static program is
    compiled into the methods. Only the address and input registers vary. -/
namespace Koto.Port.Target

def opcode : Op → Nat
  | .ret .. => 0 | .send .. => 1 | .recv .. => 2 | .close => 3
  | .release .. => 4 | .acquire .. => 5 | .delegate .. => 6 | .accept .. => 7

def slot : Op → Nat
  | .send _ _ (some r) _ | .recv _ _ (some r) | .release r
  | .acquire r | .delegate r | .accept r => r.name+1
  | _ => 0

def size : Op → Nat
  | .ret n _ | .recv _ n _ | .send _ n _ _ => n
  | _ => 0

def fields (a : Op) : List Word :=
  [.lit (opcode a), .lit (slot a), .lit (size a),
    match a with | .send _ _ _ e | .ret _ e => e | _ => .lit 0]

def names := ["KotoOffer", "KotoSlot", "KotoSize", "KotoValue"]

def reads : Op → Bool | .recv .. => true | _ => false

def registers (xs : List Op) := (xs.filter reads).length

abbrev Address := Op × Nat

def offsets (p : Interface) := p.code.zipIdx

def reg (p : Interface) (pc : Nat) := registers (p.code.take pc)

def invalid := 4294967295

namespace Text

def pc (t : String) := if t == "go" then "s.pc" else if t == "ts" then "this.pc" else "pc"
def cell (t : String) (i : Nat) :=
  (if t == "go" then "s." else if t == "ts" then "this." else "") ++ "data[" ++ toString i ++ "]"

def lit (t : String) (n : Nat) :=
  if t == "go" then "uint32(" ++ toString n ++ ")"
  else if t == "ts" then toString n else toString n ++ "u"

def word (t : String) : Word → String
  | .input i => cell t i
  | .lit n => lit t n
  | .offset n x => "(" ++ lit t n ++ " + " ++ word t x ++ ")"
  | .pair n x y => "(" ++ word t x ++ " * " ++ lit t n ++ " + " ++ word t y ++ ")"
  | .field n m x =>
    let q := "(" ++ word t x ++ " / " ++ lit t n ++ ")"
    "(" ++ (if t == "ts" then "Math.floor" else "") ++ q ++ " % " ++ lit t m ++ ")"
  | .payload n m x =>
    (if t == "ts" then "this." else "") ++ "kotoSub(" ++ word t x ++ ", " ++ lit t n ++ ", " ++ lit t m ++ ")"
  | .choose n x a b =>
    (if t == "ts" then "this." else "") ++ "kotoPick(" ++ word t x ++ ", " ++ lit t n ++ ", " ++
      word t a ++ ", " ++ word t b ++ ")"

def fn (t name : String) (params : List String) (body : String) (helper := false) :=
  let args := String.intercalate ", " <| params.map fun p =>
    match t with
    | "go" => p ++ " uint32"
    | "ts" => p ++ ": number"
    | "cs" => "uint " ++ p
    | _ => "std::uint32_t " ++ p
  let method := name ++ "(" ++ args ++ ")"
  let head := match t with
    | "go" => (if helper then "func " else "func (s *Endpoint) ") ++ method ++ " uint32"
    | "ts" => method ++ ": number"
    | "cs" => (if helper then "private static " else "public ") ++ "uint " ++ method
    | _ => "std::uint32_t " ++ method
  head ++ " {\n" ++ body ++ "}\n"

def dispatch (t : String) (p : Interface) (branch : Address → String) (fallback : Nat) :=
  "    switch " ++ (if t == "go" then pc t else "(" ++ pc t ++ ")") ++ " {\n" ++
  String.join ((offsets p).map fun a => "    case " ++ toString a.2 ++ ": " ++ branch a ++ "\n") ++
  "    }\n    return " ++ toString fallback ++ ";\n"

def commit (t : String) (p : Interface) (a : Address) :=
  let (op,i) := a
  let store := match op with
    | .recv _ n _ =>
      let bad := (if t == "ts" then "(reply >>> 0) !== reply || " else "") ++ "reply >= " ++ lit t n
      "if (" ++ bad ++ ") { " ++ pc t ++ " = " ++ lit t invalid ++ "; return 0; }; " ++
        cell t (reg p i) ++ " = reply; "
    | _ => ""
  if calls op == 0 then "return 0;" else store ++ pc t ++ " = " ++ toString (i+1) ++ "; return 1;"

def render (t : String) (p : Interface) : String :=
  let count := toString (registers p.code)
  let (first,last) := match t with
    | "go" => ("package koto\n\ntype Endpoint struct {\n    pc uint32\n    data [" ++ count ++ "]uint32\n}\n\n","")
    | "ts" => ("export class Endpoint {\nprivate pc = 0;\nprivate data = new Uint32Array(" ++ count ++ ");\n","}\n")
    | "cs" => ("public sealed class Endpoint {\nprivate uint pc;\nprivate readonly uint[] data = new uint[" ++ count ++ "];\n","}\n")
    | _ => ("#pragma once\n#include <array>\n#include <cstdint>\nnamespace koto {\nclass Endpoint {\n    std::uint32_t pc{};\n    std::array<std::uint32_t, " ++ count ++ "> data{};\npublic:\n","};\n}\n")
  let helpers :=
    fn t "kotoSub" ["v","n","m"] "    if (v < n) { return 0; };\n    return (v - n) % m;\n" true ++
    fn t "kotoPick" ["v","n","x","y"] "    if (v < n) { return x; };\n    return y;\n" true
  first ++ helpers ++ fn t "KotoPosition" [] ("    return " ++ pc t ++ ";\n") ++
    String.join (names.zipIdx.map fun (name,k) => fn t name []
      (dispatch t p (fun (op,_) => "return " ++ word t ((fields op)[k]?.getD (.lit 0)) ++ ";") invalid)) ++
    fn t "KotoCommit" ["reply"] (dispatch t p (commit t p) 0) ++ last

end Text

namespace Wasm
open WasmBinary

-- A fixed five-byte signed LEB preserves the bit pattern above 2^31.
def const32 (n : Nat) : List UInt8 :=
  0x41 :: ((List.range 4).map fun i => (128 + (n / 128^i) % 128).toUInt8) ++
    [(n / 128^4 + (if n < 2^31 then 0 else 112)).toUInt8]

def word : Word → List UInt8
  | .lit n => const32 n
  | .input i => 0x23 :: uleb (i+1)
  | .offset n v => word v ++ const32 n ++ [0x6a]
  | .pair n a b => word a ++ const32 n ++ [0x6c] ++ word b ++ [0x6a]
  | .field n m v => word v ++ const32 n ++ [0x6e] ++ const32 m ++ [0x70]
  | .payload n m v =>
    word v ++ [0x22,0] ++ const32 n ++ [0x6b] ++ const32 m ++ [0x70,0x41,0,0x20,0] ++
      const32 n ++ [0x4f,0x1b]
  | .choose n v a b => word a ++ word b ++ word v ++ const32 n ++ [0x49,0x1b]

def body (code : List UInt8) := sized ([1,1,0x7f] ++ code ++ [0x0b])
def dispatch (p : Interface) (branch : Address → List UInt8) (fallback : Nat) :=
  body ((offsets p).flatMap (fun (op,i) =>
    [0x23,0] ++ const32 i ++ [0x46,0x04,0x40] ++ branch (op,i) ++ [0x0f,0x0b]) ++ const32 fallback)

def commit (p : Interface) (a : Address) : List UInt8 :=
  let (op,i) := a
  let store := match op with
    | .recv _ n _ => [0x20,0] ++ const32 n ++ [0x4f,0x04,0x40] ++ const32 invalid ++
        [0x24,0,0x41,0,0x0f,0x0b,0x20,0,0x24] ++ uleb (reg p i+1)
    | _ => []
  if calls op == 0 then const32 0 else store ++ const32 (i+1) ++ [0x24,0,0x41,1]

def render (p : Interface) : ByteArray :=
  let methods := ["KotoPosition"] ++ names ++ ["KotoCommit"]
  let entries := methods.zipIdx.flatMap fun (n,i) => name n ++ [0] ++ uleb i
  let count := registers p.code + 1
  let globals : List UInt8 := (List.replicate count [0x7f,1,0x41,0,0x0b]).flatten
  let getters := names.zipIdx.flatMap fun (_,k) =>
    dispatch p (fun (op,_) => word ((fields op)[k]?.getD (.lit 0))) invalid
  let binary : List UInt8 := [0,97,115,109,1,0,0,0] ++
    sectionBytes 1 [2,0x60,0,1,0x7f,0x60,1,0x7f,1,0x7f] ++
    sectionBytes 3 [6,0,0,0,0,0,1] ++
    sectionBytes 6 (uleb count ++ globals) ++
    sectionBytes 7 (uleb methods.length ++ entries) ++
    sectionBytes 10 ([6] ++ body [0x23,0] ++ getters ++ dispatch p (commit p) 0)
  ⟨binary.toArray⟩
end Wasm

def write (p : Interface) (out : System.FilePath) : IO Unit := do
  unless p.valid do throw <| IO.userError "invalid protocol"
  match out.extension with
  | some "wasm" => IO.FS.writeBinFile out (Wasm.render p)
  | some t =>
    unless ["go","hpp","cs","ts"].contains t do throw <| IO.userError "unknown target"
    IO.FS.writeFile out (Text.render t p)
  | none => throw <| IO.userError "missing target extension"

end Koto.Port.Target
