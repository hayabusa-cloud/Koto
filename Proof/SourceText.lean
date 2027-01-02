import Proof.Principal
import Proof.Core

/-! The source of a portable artifact is a byte string. Positions are byte
    offsets so that a tail control binding gets the same fresh name after
    comments, a byte order mark or a multibyte identifier. -/
namespace Koto.SourceText

structure Token where
  text : String
  pos : Nat

private def letter (c : Char) := c.isAlpha || c == '_' || c.toNat ≥ 128
private def part (c : Char) := letter c || c.isDigit

private def lineEnd (s : List Char) := s.dropWhile (· != '\n')

private def blockEnd : List Char → Option (List Char)
  | '*' :: '/' :: cs => some cs
  | _ :: cs => blockEnd cs
  | [] => none

private def lex : Nat → Nat → List Char → List Token → Option (List Token)
  | _, _, [], acc => some acc.reverse
  | 0, _, _, _ => none
  | fuel+1, i, c :: cs, acc => do
    if c.isWhitespace || (i == 0 && c.toNat == 65279) then
      return ← lex fuel (i + c.utf8Size) cs acc
    if let d :: ds := cs then
      if c == '/' && (d == '/' || d == '*') then
        let rest ← if d == '/' then some (lineEnd ds) else blockEnd ds
        let skipped := ds.take (ds.length - rest.length)
        return ← lex fuel (i + 2 + (String.ofList skipped).utf8ByteSize) rest acc
      let pair := String.ofList [c,d]
      if ["&&","||","==","!="].contains pair then
        return ← lex fuel (i+2) ds (⟨pair,i⟩ :: acc)
    if letter c then
      let name := String.ofList (c :: cs.takeWhile part)
      return ← lex fuel (i + name.utf8ByteSize) (cs.dropWhile part) (⟨name,i⟩ :: acc)
    guard ("{}(),:;.!?=|".toList.contains c)
    lex fuel (i+1) cs (⟨String.ofList [c],i⟩ :: acc)

/-- An optional offset points at the opening brace of an embedded Go block.
    Only the host checker interprets its contents. The witness still includes
    every byte, and a cut anywhere except after the final `go {` is refused. -/
def scan (bytes : ByteArray) (host : Option Nat := none) : Option (List Token) := do
  let endPos := host.elim bytes.size (· + 1)
  guard (endPos ≤ bytes.size)
  let data := if host.isNone then bytes else bytes.extract 0 endPos
  let chars ← if data.data.toList.all (· < 128) then
      pure (data.data.toList.map fun b => Char.ofNat b.toNat)
    else String.toList <$> String.fromUTF8? data
  let ts ← lex endPos 0 chars []
  if host.isNone then return ts
  let ⟨"{",i⟩ :: ⟨"go",_⟩ :: rest := ts.reverse | none
  guard (some i == host)
  return rest.reverse

structure Cursor where
  tokens : List Token
  holes : List Sequence.Ty := []

abbrev Read := StateT Cursor Option

def token : Read Token
  | ⟨t :: ts, h⟩ => some (t, ⟨ts,h⟩)
  | _ => none

def pop : Read String := do return (← token).text
def peek : Read String := do return ((← get).tokens.headD ⟨"",0⟩).text
def remaining : Read Nat := do return (← get).tokens.length + 1

def expect (x : String) : Read Unit := do guard ((← pop) == x)

def consume (x : String) : Read Bool := do
  if (← peek) != x then return false
  expect x
  return true

def isIdent (s : String) := letter (s.toList.headD ' ')

def name : Read String := do
  let s ← pop
  guard (isIdent s)
  return s

def binder : Read String := do
  let s ← name
  guard (!["_","resource","session","send","recv","as","close","release","return",
    "if","else","true","false","Unit","Bool","end","none"].contains s)
  return s

def finish (p : Read α) (bytes : ByteArray) (host : Option Nat := none)
    (holes : List Sequence.Ty := []) : Option α := do
  let (a,⟨[],[]⟩) ← p.run ⟨← scan bytes host, holes⟩ | none
  return a

def priority : String → Nat
  | "||" => 1
  | "&&" => 2
  | "==" | "!=" => 3
  | _ => 0

def kind : Read Sequence.Kind := do
  match ← pop with
  | "fd" => return .fd
  | "buffer" => return .buffer
  | _ => failure

def resources (rs : List (String × Sequence.Kind)) :=
  rs.zipIdx.map fun ((_,k),i) => Sequence.Resource.mk k i

open Principal

private def constructorExpr : Nat → Read Principal.Expr
  | 0 => failure
  | n+1 => do
    match ← pop with
    | "true" => return .lit true
    | "false" => return .lit false
    | "inl" => return .inl (← constructorExpr n)
    | "inr" => return .inr (← constructorExpr n)
    | "(" =>
      if ← consume ")" then return .unit
      let x ← constructorExpr n
      let y ← if ← consume "," then pure (.pair x (← constructorExpr n)) else pure x
      expect ")"
      return y
    | _ => failure

def constructorFrom (bytes : ByteArray) : Option Principal.Expr :=
  finish (constructorExpr bytes.size) bytes

private def variableName (i : Nat) := "a" ++ toString i

/-- The displayed quantifiers follow the order in which constructors
    introduce holes. Even the left hole of an inr follows its operand. -/
private def displayAt : Scheme → Nat → String × Nat
  | .unit, n => ("Unit",n)
  | .bool, n => ("Bool",n)
  | .fresh, n => (variableName n,n+1)
  | .prod a b, n =>
    let (x,i) := displayAt a n
    let (y,j) := displayAt b i
    ("(" ++ x ++ " × " ++ y ++ ")",j)
  | .sum .fresh b, n =>
    let (y,i) := displayAt b n
    ("(" ++ variableName i ++ " + " ++ y ++ ")",i+1)
  | .sum a b, n =>
    let (x,i) := displayAt a n
    let (y,j) := displayAt b i
    ("(" ++ x ++ " + " ++ y ++ ")",j)

def display (s : Scheme) : String :=
  let (body,n) := displayAt s 0
  if n == 0 then body
  else "∀ " ++ String.intercalate " " ((List.range n).map variableName) ++ ". " ++ body

/-- A constructor is checked at every ground instance of its actual text. -/
theorem instances {bytes : ByteArray} {e : Principal.Expr} (read : constructorFrom bytes = some e)
    (t : Ty) :
    ((constructorFrom bytes).map fun x => (infer x).fits t) = some true ↔ Typed e t := by
  rw [read,Option.map_some,Option.some.injEq,principal]

end Koto.SourceText
