import Proof.SourceText
import Proof.Delimited
import Proof.EndpointHost

/-! Independent admission of named finite endpoints. A shift contributes
    one type hint. The hint is used only by the checked control elaborator.
    Branches are read before any closed condition is evaluated. -/
namespace Koto.FiniteText
open SourceText
open Sequence (Ty Session)
open Surface (Expr)
open Delimited (Term)

/-- A certificate must prove that elaboration succeeded. Keep evaluation
    total even while Lean reports a failed proof in an invalid certificate.
    In particular a following executable check cannot project from none. -/
def checked (p : Option Surface.Program) (_ : p.isSome = true) : Surface.Program :=
  p.getD (.pure (.literal .unit))

theorem checked_exact (ok : p.isSome = true) : p = some (checked p ok) := by
  cases p with
  | none => contradiction
  | some => rfl

private def payload : Read Ty := do
  match ← pop with
  | "Bool" => return .bool
  | "Unit" => return .unit
  | _ => failure

private def session : Nat → Read Session
  | 0 => failure
  | n+1 => do
    let t ← pop
    if t == "end" then return .end
    guard (t == "!" || t == "?")
    let ty ← payload
    expect "."
    let next ← session n
    return if t == "!" then .send ty next else .recv ty next

private def invert (x : Expr) : Expr := .choose x (.literal (.bool false)) (.literal (.bool true))

private def size : Expr → Nat
  | .choose a b c => 1 + size a + size b + size c
  | _ => 1

private def binary (op : String) (a b : Expr) : Expr :=
  match op with
  | "||" => .choose a (.literal (.bool true)) b
  | "&&" => .choose a b (.literal (.bool false))
  | _ =>
    let (x,y) := if size a < size b then (b,a) else (a,b)
    if op == "==" then .choose x y (invert y) else .choose x (invert y) y

private def expr : Nat → Nat → Read Expr
  | 0, _ => failure
  | n+1, lo => do
    let mut a ← match ← pop with
      | "true" => pure (Expr.literal (.bool true))
      | "false" => pure (.literal (.bool false))
      | "!" => invert <$> expr n 3
      | "(" => do
        if ← consume ")" then return .literal .unit
        let e ← expr n 0
        expect ")"
        pure e
      | x => do guard (isIdent x); pure (.var x)
    for _ in [:n] do
      let op ← peek
      if priority op ≤ lo then return a
      expect op
      a := binary op a (← expr n (priority op))
    return a

private def value : Read Expr := do expr (← remaining) 0

private def parameters : Nat → Read JoinArguments.Params
  | 0 => failure
  | n+1 => do
    let x ← binder
    expect ":"
    let k ← peek
    let ty ← if k == "fd" || k == "buffer" then
        JoinArguments.ParamType.owner <$> kind
      else JoinArguments.ParamType.scalar <$> payload
    if ← consume "," then return (x,ty) :: (← parameters n)
    expect ")"
    return [(x,ty)]

private abbrev Names := List (String × String)

-- A resumption can splice two disjoint scopes with the same spelling.
-- The introducing statement's byte position distinguishes their slots.
private def localName (inner : Bool) (pos : Nat) (x : String) :=
  if inner then x ++ "$" ++ toString pos else x

private def resolve (env : Names) : Expr → Expr
  | .var x => .var ((env.lookup x).getD x)
  | .choose x y n => .choose (resolve env x) (resolve env y) (resolve env n)
  | .literal v => .literal v

private def edge (env : Names) (ps : JoinArguments.Params) : Read (List Expr) := do
  expect "{"
  expect "("
  let mut args := []
  for (_,k) in ps do
    if !args.isEmpty then expect ","
    let x ← match k with
      | .scalar _ => resolve env <$> value
      | .owner _ => Expr.var <$> name
    args := x :: args
  expect ")"
  expect "}"
  return args.reverse

private def hole : Read Ty := do
  let s ← get
  let t :: ts := s.holes | failure
  set {s with holes := ts}
  return t

private def body : Nat → List String → Bool → Names → Read Term
  | 0, _, _, _ => failure
  | n+1, owners, inside, env => do
    let ⟨op,pos⟩ ← token
    let fresh := localName inside pos
    if op == "if" then
      let t ← resolve env <$> value
      expect "{"
      let y ← body n owners inside env
      expect "}"
      if inside && (← peek) != "else" then return .branch t y (← body n owners inside env)
      expect "else"
      expect "{"
      let z ← body n owners inside env
      expect "}"
      return .branch t y z
    if op == "let" && (← peek) == "(" then
      expect "("
      let ps ← parameters n
      expect "="
      expect "if"
      let t ← resolve env <$> value
      let y ← edge env ps
      expect "else"
      let z ← edge env ps
      expect ";"
      let more := ps.filterMap fun (x,k) => match k with
        | .owner _ => some x
        | _ => none
      let next := ps.map (fun (x,_) => (x,fresh x)) ++ env
      return .join t (ps.map (Prod.map fresh id)) y z (← body n (more ++ owners) inside next)
    if op == "let" || op == "return" then
      let tail := op == "return"
      let (raw,offset) ← if tail then do
          let t :: _ := (← get).tokens | failure
          pure ("$return" ++ toString t.pos,t.pos)
        else do
          let x ← binder
          expect "="
          pure (x,pos)
      let x := localName inside offset raw
      let nextEnv := (raw,x) :: env
      let e ← value
      if let .var word := e then
        let next ← peek
        if (word == "reset" && next == "{") ||
            ((word == "shift" || word == "resume") && isIdent next) then
          let k ← if word == "reset" then pure "" else binder
          let wrap ← if word == "resume" then do
              expect "("
              let a ← resolve env <$> value
              expect ")"
              pure (Term.resume x k a)
            else do
              let h ← if word == "shift" then hole else pure Ty.unit
              expect "{"
              let clause ← body n owners true env
              expect "}"
              pure (if word == "shift" then Term.shift x k h clause else Term.reset x clause)
          expect ";"
          if tail then return wrap (.ret (.var x))
          return wrap (← body n owners inside nextEnv)
        if !tail && owners.contains word then
          expect ";"
          return .seq (.move x word) (← body n (x :: owners) inside nextEnv)
      expect ";"
      if tail then return .ret (resolve env e)
      return .seq (.define x (resolve env e)) (← body n owners inside nextEnv)
    if op == "recv" then
      let t ← payload
      if ← consume "as" then
        let x ← binder
        expect ";"
        return .seq (.recv t (some (fresh x))) (← body n owners inside ((x,fresh x) :: env))
      expect ";"
      return .seq (.recv t none) (← body n owners inside env)
    let line ← match op with
      | "send" => OwnedSurface.Line.send <$> (resolve env <$> value)
      | "close" => pure .close
      | "release" => OwnedSurface.Line.release <$> name
      | _ => failure
    expect ";"
    return .seq line (← body n owners inside env)

structure Input where
  inputs : OwnedSurface.Inputs
  channel : Option Session
  term : Term

private def endpoint : Read Input := do
  let mut ds := []
  for _ in [:(← remaining)] do
    if !(← consume "resource") then break
    let k ← kind
    let x ← name
    expect ";"
    ds := (x,k) :: ds
  expect "session"
  let channel ← if ← consume "none" then pure none else some <$> session (← remaining)
  expect ";"
  return ⟨ds.reverse,channel,← body (← remaining) (ds.map Prod.fst) false []⟩

structure Source where
  names : List String
  initial : Sequence.State
  program : Surface.Program
  deriving DecidableEq

/-- The straight-line host path keeps the submitted action order. -/
def linear : Sequence.Program → Surface.Program
  | .pure v => .pure (.literal v)
  | .seq (.send v) p => .send (.literal v) (linear p)
  | .seq a p => .action a (linear p)

def read (bytes : ByteArray) (host : Option Nat) (holes : List Ty) : Option Source := do
  let i ← finish endpoint bytes host holes
  let authored ← Delimited.expand i.inputs i.term
  let p ← JoinSelection.elaborate i.inputs authored
  return ⟨i.inputs.map Prod.fst,⟨resources i.inputs,i.channel⟩,p⟩

def derive (bytes : ByteArray) (host : Option Nat) (holes : List Ty) : Option (Source × Sequence.Result) := do
  let s ← read bytes host holes
  return (s, ← Surface.check s.program s.names s.initial)

theorem typed (h : derive bytes host holes = some (s,out)) :
    read bytes host holes = some s ∧ s.initial.WF ∧ Surface.Typed s.names [] s.program s.initial out := by
  obtain ⟨r,hr,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,hv'⟩ := Option.bind_eq_some_iff.mp e
  cases hv'
  exact ⟨hr,Surface.check_iff.mp hv⟩

theorem layout (h : read bytes host holes = some s) :
    Installed.fits (Installed.slotsOf s.initial.owned) s.initial.owned := by
  obtain ⟨i,_,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,_,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨p,_,last⟩ := Option.bind_eq_some_iff.mp e
  cases last
  apply Installed.numbered
  simp [resources,List.map_map,Function.comp_def,List.zipIdx_map_snd,List.range_eq_range']

/-- Neither the printed layout nor a successful driver run is a premise.
    A rejected poll or a failed owner replay also gives the same answer. -/
theorem admission (h : derive bytes host holes = some (s,out))
    (spec : Surface.specialize s.program [] = some b)
    (graph : Branch.matchCode code 0 b = true)
    (made : EndpointRender.render ext code = .ok file)
    (loans : Lifetime.Loans) (events : List BranchExecution.Event) :
    ((EndpointHost.execute ext code.length file (Installed.slotsOf s.initial.owned) 0 events).isSome ∧
      (Installed.replay loans ⟨s.initial.owned,{}⟩ events).isSome) ↔
    (BranchExecution.execute loans (Installed.start b s.initial) events).isSome := by
  have ⟨hr,wf,t⟩ := typed h
  have ok := Surface.checked_specializes (Surface.check_iff.mpr ⟨wf,t⟩) spec
  exact EndpointHost.admission (state := Installed.start b s.initial) (out := out)
    made ⟨ok,layout hr,Branch.matchCode_sound graph⟩ loans events

end Koto.FiniteText
