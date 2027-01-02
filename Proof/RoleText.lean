import Proof.RoleValues
import Proof.EndpointHost

/-! Independent recurring-role reader. Check nominal types before flattening.
    The state headers, session word, resource names and service laws all come
    from the source. Specialization cannot supply a missing declaration. -/
namespace Koto.Role.Text
open SourceText

deriving instance DecidableEq for Body
deriving instance DecidableEq for Decl
deriving instance DecidableEq for Spec
deriving instance DecidableEq for Contract

structure Document where
  role : String
  names : List String
  spec : Spec
  contract : Option Contract
  deriving DecidableEq

private abbrev Labels := List (String × Fields)
private abbrev Word := List (Bool × String)

private def header (s : Scope) : Read (String × Fields) := do
  let x ← ident
  return (x,← fields s)

/-- Collect every state signature first, including declarations after
    the caller. The second pass consumes all bodies and checks the order. -/
private def signatures (s : Scope) : List Token → Option Labels
  | [] => some []
  | t :: ts => do
    if t.text != "state" then return ← signatures s ts
    let (h,_) ← (header s).run ⟨ts,[]⟩
    return h :: (← signatures s ts)

private def destination (s : Scope) (labels : Labels) (env : Env) : Read (Nat × List Expr) := do
  let x ← ident
  let some i := (labels.map Prod.fst).idxOf? x | failure
  let some ps := labels.lookup x | failure
  let args ← tuple (value s env)
  expect ";"
  return (i,← arguments ps args)

private def turn (s : Scope) (labels : Labels) : Nat → Env → Word → Read Body
  | 0, _, _ => failure
  | n+1, env, word => do
    match ← pop with
    | "send" =>
      let (true,t) :: rest := word | failure
      let v ← value s env
      guard (v.type == t)
      expect ";"
      return v.bits.foldr Body.send (← turn s labels n env rest)
    | "recv" =>
      let (false,t) :: rest := word | failure
      expect t
      expect "as"
      let next ← bindField s env (← ident) t
      expect ";"
      return Nat.repeat Body.recv (← shape s t).width (← turn s labels n next rest)
    | "let" =>
      let x ← ident
      expect "="
      let v ← value s env
      expect ";"
      let next ← bindField s env x v.type
      return v.bits.foldr Body.bind (← turn s labels n next word)
    | "if" =>
      let e ← bit (← value s env)
      expect "{"
      let y ← turn s labels n env word
      expect "}"
      expect "else"
      expect "{"
      let z ← turn s labels n env word
      expect "}"
      return .branch e y z
    | "become" =>
      guard word.isEmpty
      let (i,args) ← destination s labels env
      return .become i args
    | "close" =>
      guard word.isEmpty
      expect ";"
      for (x,_) in s.owned do
        expect "release"
        expect x
        expect ";"
      expect "return"
      expect "("
      expect ")"
      expect ";"
      return .finish
    | _ => failure

private def states (s : Scope) : Read Spec := do
  expect "session"
  let mut word := []
  let mut bits := []
  for _ in [:(← remaining)] do
    if (← peek) == "repeat" then break
    let op ← pop
    guard (op == "!" || op == "?")
    let t ← typeName s
    let k ← shape s t
    expect "."
    word := (op == "!",t) :: word
    bits := List.replicate k.width (op == "!") ++ bits
  guard (!word.isEmpty)
  expect "repeat"
  expect ";"
  expect "start"
  let some labels := signatures s (← get).tokens | failure
  guard (!labels.isEmpty && decide (labels.map Prod.fst).Nodup)
  let (i,args) ← destination s labels []
  let mut ds := []
  for h in labels do
    expect "state"
    guard ((← header s) == h)
    let env ← bindings s h.2
    expect "{"
    let mut inv := Expr.lit true
    if ← consume "invariant" then
      inv ← bit (← value s env)
      expect ";"
    let b ← turn s labels (← remaining) env word.reverse
    expect "}"
    ds := Decl.mk (width env) inv b :: ds
  return ⟨ds.reverse,bits.reverse,resources s.owned,i,args.map (Expr.eval [])⟩

private def service (s : Scope) : Read (Spec × Contract) := do
  guard s.owned.isEmpty
  expect "("
  let initial ← value s []
  expect ","
  let f ← ident
  expect ")"
  let some fn := s.functions.lookup f | failure
  let [(_,st),(_,input)] := fn.params | failure
  let [(_,reply),(_,next)] := (← shape s fn.result.type).fields | failure
  guard (st == next && st == initial.type)
  let mut laws := []
  let mut names := []
  if !(← consume ";") then
    expect "{"
    for _ in [:(← remaining)] do
      if !(← consume "law") then break
      let x ← ident
      guard (!names.contains x)
      names := x :: names
      expect "("
      let a ← ident
      expect ","
      let b ← ident
      expect ","
      let c ← ident
      expect ")"
      let env ← bindings s [(a,st),(b,input),(c,fn.result.type)]
      expect "="
      laws := (← bit (← value s env)) :: laws
      expect ";"
    guard (!laws.isEmpty)
    expect "}"
  let contract : Contract :=
    ⟨(← shape s st).width,(← shape s input).width,(← shape s reply).width,laws.reverse⟩
  let answer := fn.result.bits.take contract.replyWidth
  let successor := fn.result.bits.drop contract.replyWidth
  guard (contract.accepts answer successor)
  return (contract.program (initial.bits.map (Expr.eval [])) answer successor,contract)

private def program (rs : List Rewrite) : Read Document := do
  expect "role"
  let x ← ident
  expect "{"
  let s ← declarations rs
  let names := s.owned.map Prod.fst
  let d ← if ← consume "serve" then do
      let (p,c) ← service s
      pure (Document.mk x names p (some c))
    else do pure (Document.mk x names (← states s) none)
  expect "}"
  return d

def document (bytes : ByteArray) (host : Option Nat) (rs : List Rewrite) :=
  finish (program rs) bytes host

def read (bytes : ByteArray) : Option (List String × Spec) :=
  (document bytes none []).map fun d => (d.names,d.spec)

/-- Keep the decoded role as the subject of every poll history. -/
theorem implements (decoded : read bytes = some (names,s)) (ok : check s g entries = true)
    (qs : List Poll) :
    ∃ ops next dst,
      (read bytes).bind (fun (_,p) => run (source p) (.again p.start) qs) = some (ops,next) ∧
      run (target g) 0 qs = some (ops,dst) ∧ fits g entries dst next = true ∧
      ops.length = qs.length := by
  obtain ⟨ops,next,dst,hs,ht,align⟩ := preserves ok qs
  exact ⟨ops,next,dst,by rw [decoded]; exact hs,ht,align,poll_count ht⟩

def derive (bytes : ByteArray) (host : Option Nat) (rs : List Rewrite)
    (g : Branch.Code) (entries : Entries) : Option Document := do
  let d ← document bytes host rs
  if check d.spec g entries then some d else none

theorem checked (h : derive bytes host rs g es = some d) :
    document bytes host rs = some d ∧ check d.spec g es = true ∧
    Installed.fits (Installed.slotsOf d.spec.owned) d.spec.owned := by
  obtain ⟨r,hr,e⟩ := Option.bind_eq_some_iff.mp h
  split at e
  · rename_i ok
    cases e
    refine ⟨hr,ok,Installed.fits_of_distinct ?_⟩
    simp only [check,Bool.and_eq_true] at ok
    exact of_decide_eq_true ok.1.1.1.2
  · contradiction

/-- The message direction and environment extension belong to the rule
    for the current constructor. Branches share the same input judgment. -/
inductive Typed (s : Spec) : Nat → List Bool → Body → Prop where
  | recv : Typed s (w+1) tail b → Typed s w (false :: tail) (.recv b)
  | send : e.scoped w = true → Typed s w tail b → Typed s w (true :: tail) (.send e b)
  | bind : e.scoped w = true → Typed s (w+1) word b → Typed s w word (.bind e b)
  | branch : t.scoped w = true → Typed s w word y → Typed s w word n →
      Typed s w word (.branch t y n)
  | become : (∀ a ∈ args, Expr.scoped w a = true) →
      (s.decls[i]?.map Decl.width = some args.length) → Typed s w [] (.become i args)
  | finish : Typed s w [] .finish

theorem typed_iff {s : Spec} {w word b} : typed s w word b = true ↔ Typed s w word b := by
  constructor
  · intro h
    induction b generalizing w word with
    | recv _ ih =>
      cases word with
      | nil => contradiction
      | cons a rest =>
        cases a <;> simp [typed] at h
        exact .recv (ih h)
    | send _ _ ih =>
      cases word with
      | nil => contradiction
      | cons a rest =>
        cases a <;> simp [typed] at h
        exact .send h.1 (ih h.2)
    | bind _ _ ih =>
      simp [typed] at h
      exact .bind h.1 (ih h.2)
    | branch _ _ _ hy hn =>
      simp only [typed,Bool.and_eq_true] at h
      exact .branch h.1.1 (hy h.1.2) (hn h.2)
    | become =>
      cases word <;> simp [typed] at h
      exact .become h.1 (Option.map_eq_some_iff.mpr h.2)
    | finish =>
      cases word <;> simp [typed] at h
      exact .finish
  · intro h
    induction h <;> simp_all [typed]

theorem declarations_typed (h : derive bytes host rs g es = some d)
    (mem : decl ∈ d.spec.decls) :
    decl.invariant.scoped decl.width = true ∧ Typed d.spec decl.width d.spec.word decl.body := by
  have ok := (checked h).2.1
  simp only [check,Bool.and_eq_true] at ok
  have hd := List.all_eq_true.mp ok.1.1.2 decl mem
  exact ⟨(Bool.and_eq_true_iff.mp hd).1,typed_iff.mp (Bool.and_eq_true_iff.mp hd).2⟩

open Koto.Role.Execution (initial polls offers named)

/-- Refusal is observable. In particular the same declaration must
    authorize the offered action and the independently replayed owner. -/
theorem admission (h : derive bytes host rs g es = some d)
    (made : EndpointRender.render ext g = .ok file)
    (loans : Lifetime.Loans) (events : List BranchExecution.Event) (after : Installed.Host) :
    let s := d.spec
    let slots := Installed.slotsOf s.owned
    ((∃ j, EndpointHost.execute ext g.length file slots 0 events = some j) ∧
      Installed.replay loans (initial s) events = some after) ↔
    (named slots events = true ∧
      (∃ last, run (source s) (.again s.start) (polls events) = some (offers events,last)) ∧
      Installed.replay loans (initial s) events = some after) := by
  obtain ⟨_,ok,schema⟩ := checked h
  dsimp only
  rw [EndpointHost.run_eq made]
  exact Execution.accepts_iff ok (Execution.start (loans := loans) ok schema).1

theorem residual (h : derive bytes host rs g es = some d)
    (made : EndpointRender.render ext g = .ok file)
    (ran : EndpointHost.execute ext g.length file (Installed.slotsOf d.spec.owned) 0 events = some pc)
    (owner : Installed.replay loans (initial d.spec) events = some after) :
    Execution.Result d.spec g es (Installed.slotsOf d.spec.owned) loans events pc after :=
  EndpointHost.recurring made (checked h).2.1 (checked h).2.2 ran owner

end Koto.Role.Text
