import Proof.RoleSites

/-! An independent reader for Boolean state roles. The input is the source
    byte array. Names, arities, resource slots and both arms of every branch
    are resolved before checking any specialized address. -/
namespace Koto.Role.Text

deriving instance DecidableEq for Expr
deriving instance DecidableEq for Body
deriving instance DecidableEq for Decl
deriving instance DecidableEq for Spec

private def letter (c : Char) := c.isAlpha || c == '_'
private def part (c : Char) := letter c || c.isDigit

private def scan : Nat → List Char → Option (List String)
  | _, [] => some []
  | 0, _ => none
  | n+1, c :: cs => do
    if c.isWhitespace then return ← scan n cs
    if letter c then
      let name := String.ofList (c :: cs.takeWhile part)
      return name :: (← scan n (cs.dropWhile part))
    if let d :: ds := cs then
      let pair := String.ofList [c,d]
      if ["&&","||","==","!="].contains pair then return pair :: (← scan n ds)
    guard ("{}(),:;.!?=".toList.contains c)
    return String.ofList [c] :: (← scan n cs)

private abbrev Read := StateT (List String) Option

private def take : Read String
  | [] => none
  | t :: ts => some (t,ts)

private def peek : Read String := do return (← get).headD ""

private def expect (s : String) : Read Unit := do
  guard ((← take) == s)

private def ident : Read String := do
  let s ← take
  guard (letter (s.toList.headD ' ') && !["_","resource","session","send","recv","as",
    "close","release","return","if","else","true","false","Unit","Bool","end","none",
    "role","type","fn","state","start","become","invariant","repeat","select"].contains s)
  return s

private def fresh (names : List String) : Read String := do
  let x ← ident
  guard (!names.contains x)
  return x

private def repeated (first : String) (p : Read α) : Nat → Read (List α)
  | 0 => failure
  | n+1 => do
    if (← peek) != first then return []
    expect first
    return (← p) :: (← repeated first p n)

private def tuple (p : Read α) : Read (List α) := do
  expect "("
  let mut xs := []
  if (← peek) != ")" then
    xs := (← p) :: (← repeated "," p ((← get).length + 1))
  expect ")"
  return xs

private def invert (e : Expr) := Expr.ite e (.lit false) (.lit true)

private def prec : String → Nat
  | "||" => 1
  | "&&" => 2
  | "==" | "!=" => 3
  | _ => 0

private def combine (op : String) (a b : Expr) : Expr :=
  match op with
  | "||" => .ite a (.lit true) b
  | "&&" => .ite a b (.lit false)
  | _ =>
    let bit := Expr.ite (.ite a b (invert b)) (.lit true) (.lit false)
    if op == "==" then bit else invert bit

private def expr (env : List String) : Nat → Nat → Read Expr
  | 0, _ => failure
  | n+1, lo => do
    let mut a ← match ← take with
      | "true" => pure (Expr.lit true)
      | "false" => pure (.lit false)
      | "!" => invert <$> expr env n 3
      | "(" => do
        let e ← expr env n 0
        expect ")"
        pure e
      | "select" => do
        let [t,y,z] ← tuple (expr env n 0) | failure
        pure (.ite t y z)
      | x => do
        let some i := env.idxOf? x | failure
        pure (.slot i)
    for _ in [:n] do
      let op ← peek
      if prec op ≤ lo then return a
      expect op
      a := combine op a (← expr env n (prec op))
    return a

private def value (env : List String) : Read Expr := do
  expr env (← get).length 0

private def call (labels env : List String) : Read (Nat × List Expr) := do
  let some i := labels.idxOf? (← ident) | failure
  let args ← tuple (value env)
  expect ";"
  return (i,args)

private def turn (labels resources : List String) : Nat → List String → Read Body
  | 0, _ => failure
  | n+1, env => do
    match ← take with
    | "send" =>
      let e ← value env
      expect ";"
      return .send e (← turn labels resources n env)
    | "recv" =>
      expect "Bool"
      expect "as"
      let name ← fresh (resources ++ env)
      expect ";"
      return .recv (← turn labels resources n (env ++ [name]))
    | "let" =>
      let name ← fresh (resources ++ env)
      expect "="
      let e ← value env
      expect ";"
      return .bind e (← turn labels resources n (env ++ [name]))
    | "if" =>
      let e ← value env
      expect "{"
      let y ← turn labels resources n env
      expect "}"
      expect "else"
      expect "{"
      let z ← turn labels resources n env
      expect "}"
      return .branch e y z
    | "become" =>
      let (i,args) ← call labels env
      return .become i args
    | "close" =>
      expect ";"
      for r in resources do
        expect "release"
        expect r
        expect ";"
      expect "return"
      expect "("
      expect ")"
      expect ";"
      return .finish
    | _ => failure

private def state (labels resources : List String) : Read (String × Decl) := do
  let name ← ident
  let params ← tuple (do
    let x ← fresh resources
    expect ":"
    expect "Bool"
    pure x)
  guard (decide params.Nodup)
  expect "{"
  let mut inv := Expr.lit true
  if (← peek) == "invariant" then
    expect "invariant"
    inv ← value params
    expect ";"
  let b ← turn labels resources (← get).length params
  expect "}"
  return (name,⟨params.length,inv,b⟩)

private def word : Nat → Read Bits
  | 0 => failure
  | n+1 => do
    let t ← take
    if t == "repeat" then return []
    guard (t == "!" || t == "?")
    expect "Bool"
    expect "."
    return (t == "!") :: (← word n)

private def resource : Read (String × Sequence.Kind) := do
  let k ← take
  guard (k == "fd" || k == "buffer")
  let x ← ident
  expect ";"
  return (x,if k == "fd" then .fd else .buffer)

/-- Collect labels before reading the bodies, so a call can name a state
    declared later. A label must occur exactly once in a declaration. -/
private def program : Read (List String × Spec) := do
  expect "role"
  let _ ← ident
  expect "{"
  let rs ← repeated "resource" resource (← get).length
  let names := rs.map Prod.fst
  guard (decide names.Nodup)
  expect "session"
  let ports ← word (← get).length
  expect ";"
  expect "start"
  let ts ← get
  let labels := (ts.zip ts.tail).filterMap fun (x,y) => if x == "state" then some y else none
  guard (decide labels.Nodup)
  let (i,args) ← call labels []
  let ds ← repeated "state" (state labels names) ts.length
  guard (ds.map Prod.fst == labels)
  expect "}"
  let held := rs.zipIdx.map fun ((_,k),j) => Sequence.Resource.mk k j
  return (names,⟨ds.map Prod.snd,ports,held,i,args.map (Expr.eval [])⟩)

def read (bytes : ByteArray) : Option (List String × Spec) := do
  let tokens ← scan bytes.size (bytes.data.toList.map fun n => Char.ofNat n.toNat)
  let (s,[]) ← program.run tokens | none
  return s

/-- Any table admitted for the decoded text implements every finite
    poll history, including unknown inputs and arbitrarily many turns. -/
theorem implements (decoded : read bytes = some (names,s)) (ok : check s g entries = true)
    (qs : List Poll) :
    ∃ ops next dst,
      (read bytes).bind (fun (_,p) => run (source p) (.again p.start) qs) = some (ops,next) ∧
      run (target g) 0 qs = some (ops,dst) ∧ fits g entries dst next = true ∧
      ops.length = qs.length := by
  obtain ⟨ops,next,dst,hs,ht,align⟩ := preserves ok qs
  exact ⟨ops,next,dst,by rw [decoded]; exact hs,ht,align,poll_count ht⟩

end Koto.Role.Text
