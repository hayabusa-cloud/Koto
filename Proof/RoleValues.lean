import Proof.SourceText
import Proof.RoleContract

/-! Name resolution and data layout for recurring endpoints. Functions
    refer only to preceding declarations. Each argument occupies a consecutive
    range of slots. The wire order is the declaration order, high bit first. -/
namespace Koto.Role.Text
open SourceText

abbrev Fields := List (String × String)

structure Shape where
  width : Nat
  fields : Fields := []

structure Value where
  type : String
  bits : List Expr

structure Function where
  params : Fields
  result : Value

abbrev Env := List (String × Value)

structure Rewrite where
  width : Nat
  before : List Expr
  after : List Expr

def Rewrite.valid (r : Rewrite) :=
  r.after.all (Expr.scoped r.width) && Reduction.agree r.width r.before r.after &&
    Reduction.check r.width r.before r.after

theorem Rewrite.sound {r : Rewrite} (h : r.valid = true) :
    (∀ bs : Bits, bs.length = r.width → r.before.map (Expr.eval bs) = r.after.map (Expr.eval bs)) ∧
      Reduction.NoLarger r.width r.before r.after := by
  simp only [valid,Bool.and_eq_true,Reduction.agree_iff,Reduction.check_iff] at h
  exact ⟨h.1.2,h.2⟩

private def boolean (b : Expr) : Value := ⟨"Bool",[b]⟩

structure Scope where
  types : List (String × Shape) := [("Bool",{width := 1})]
  constants : Env := [("true",boolean (.lit true)),("false",boolean (.lit false))]
  functions : List (String × Function) := []
  owned : List (String × Sequence.Kind) := []
  rewrites : List Rewrite := []

def ident : Read String := do
  let x ← binder
  guard (!["role","type","fn","state","start","become","invariant","repeat","select"].contains x)
  return x

private def fresh (s : Scope) (x : String) : Read Unit := do
  guard ((s.types.lookup x).isNone && (s.constants.lookup x).isNone &&
    (s.functions.lookup x).isNone && (s.owned.lookup x).isNone)

def shape (s : Scope) (t : String) : Read Shape := do
  let some k := s.types.lookup t | failure
  return k

def typeName (s : Scope) : Read String := do
  let x ← name
  let _ ← shape s x
  return x

def tuple (p : Read α) : Read (List α) := do
  expect "("
  let mut xs := []
  for _ in [:(← remaining)] do
    if (← peek) == ")" then break
    xs := (← p) :: xs
    if !(← consume ",") then break
  expect ")"
  return xs.reverse

def fields (s : Scope) : Read Fields := do
  let xs ← tuple (do
    let x ← ident
    expect ":"
    return (x,← typeName s))
  guard (decide (xs.map Prod.fst).Nodup)
  return xs

def width (env : Env) := (env.map (fun (_,v) => v.bits.length)).sum

def bindField (s : Scope) (env : Env) (x t : String) : Read Env := do
  fresh s x
  guard ((env.lookup x).isNone)
  let k ← shape s t
  let start := width env
  return (x,⟨t,(List.range k.width).map fun i => .slot (start+i)⟩) :: env

def bindings (s : Scope) (ps : Fields) : Read Env :=
  ps.foldlM (fun env (x,t) => bindField s env x t) []

def bit (v : Value) : Read Expr := do
  let ⟨"Bool",[b]⟩ := v | failure
  return b

def flatten (args : List Value) := args.flatMap Value.bits

private def negate (a : Expr) := Expr.ite a (.lit false) (.lit true)
private def equal (x y : Expr) := Expr.ite x y (negate y)

/-- Keep the larger operand in the condition when a comparison would
    duplicate a large tree. The ordinary encoding stays unchanged. -/
private def balance : Expr → Expr
  | .ite x y z =>
    let a := balance x
    let b := balance y
    let c := balance z
    if c == negate b && Reduction.nodes a < Reduction.nodes b then equal b a else .ite a b c
  | e => e

private def node (a b c : Expr) : Expr :=
  let e := Expr.ite a b c
  if Reduction.nodes e ≤ 4096 then e else balance e

private def substitute (args : Array Expr) : Expr → Expr
  | .slot i => args[i]?.getD (.slot i)
  | .ite a b c => node (substitute args a) (substitute args b) (substitute args c)
  | .lit b => .lit b

def arguments (ps : Fields) (args : List Value) : Read (List Expr) := do
  guard (ps.map Prod.snd == args.map Value.type)
  return flatten args

private def call (s : Scope) (f : String) (args : List Value) : Read Value := do
  if f == "select" then
    let [test,y,n] := args | failure
    guard (y.type == n.type)
    let t ← bit test
    return ⟨y.type,List.zipWith (node t) y.bits n.bits⟩
  if let some k := s.types.lookup f then
    guard (!k.fields.isEmpty)
    return ⟨f,← arguments k.fields args⟩
  let some fn := s.functions.lookup f | failure
  let vs ← arguments fn.params args
  return ⟨fn.result.type,fn.result.bits.map (substitute vs.toArray)⟩

private def field (s : Scope) (v : Value) (x : String) : Read Value := do
  let mut offset := 0
  for (n,t) in (← shape s v.type).fields do
    let k ← shape s t
    if x == n then return ⟨t,(v.bits.drop offset).take k.width⟩
    offset := offset + k.width
  failure

private def binary (op : String) (x y : Value) : Read Value := do
  if op == "&&" then return boolean (node (← bit x) (← bit y) (.lit false))
  if op == "||" then return boolean (node (← bit x) (.lit true) (← bit y))
  guard (x.type == y.type)
  let mut e := Expr.lit true
  for a in x.bits, b in y.bits do
    e := node (node a b (negate b)) e (.lit false)
  return boolean (if op == "==" then e else node e (.lit false) (.lit true))

private def expr (s : Scope) (env : Env) : Nat → Nat → Read Value
  | 0, _ => failure
  | n+1, lo => do
    let mut a ← match ← pop with
      | "!" => do
        let x ← bit (← expr s env n 3)
        pure (boolean (node x (.lit false) (.lit true)))
      | "(" => do
        let v ← expr s env n 0
        expect ")"
        pure v
      | x => do
        if (← peek) == "(" then
          call s x (← tuple (expr s env n 0))
        else
          let some v := (env ++ s.constants).lookup x | failure
          pure v
    for _ in [:n] do
      if !(← consume ".") then break
      a ← field s a (← ident)
    for _ in [:n] do
      let op ← peek
      if priority op ≤ lo then return a
      expect op
      a ← binary op a (← expr s env n (priority op))
    return a

def value (s : Scope) (env : Env) : Read Value := do expr s env (← remaining) 0

private def declareType (s : Scope) (x : String) : Read Scope := do
  expect "="
  if (← peek) == "(" then
    let fs ← fields s
    let ks ← fs.mapM fun (_,t) => shape s t
    let w := (ks.map Shape.width).sum
    guard (0 < w && w ≤ 4096)
    return {s with types := (x,⟨w,fs⟩) :: s.types}
  let mut labels := [← ident]
  for _ in [:(← remaining)] do
    if !(← consume "|") then break
    labels := (← ident) :: labels
  let w := labels.length.log2
  guard (0 < w && 2^w == labels.length && decide labels.Nodup)
  let mut constants := s.constants
  for label in labels.reverse, i in [:labels.length] do
    fresh s label
    guard (label != x)
    let bits := (List.range w).reverse.map fun j => Expr.lit (i.testBit j)
    constants := (label,⟨x,bits⟩) :: constants
  return {s with types := (x,{width := w}) :: s.types, constants}

/-- Proposed reductions have to start at the independently elaborated
    expression, including for closed utilities. Unused proposals are refused. -/
private def reduceValue (s : Scope) (env : Env) (v : Value) : Read (Scope × Value) := do
  let r :: rest := s.rewrites | failure
  guard (r.width == width env && r.before == v.bits && r.valid)
  return ({s with rewrites := rest},⟨v.type,r.after⟩)

private def declaration (s : Scope) : Read Scope := do
  let reduce ← consume "reduce"
  if reduce && (← peek) != "fn" then
    return (← reduceValue s [] (← value s [])).1
  let op ← pop
  if op == "resource" then
    let k ← kind
    let x ← ident
    fresh s x
    return {s with owned := s.owned ++ [(x,k)]}
  let x ← ident
  fresh s x
  if op == "type" then return ← declareType s x
  guard (op == "fn")
  let ps ← fields s
  let env ← bindings s ps
  expect ":"
  let t ← typeName s
  expect "="
  let v ← value s env
  guard (v.type == t)
  let (next,result) ← if reduce then reduceValue s env v else pure (s,v)
  return {next with functions := (x,⟨ps,result⟩) :: s.functions}

def declarations (rs : List Rewrite) : Read Scope := do
  let mut s : Scope := {rewrites := rs}
  for _ in [:(← remaining)] do
    if !["fn","type","reduce","resource"].contains (← peek) then break
    s ← declaration s
    expect ";"
  guard s.rewrites.isEmpty
  return s

end Koto.Role.Text
