import Proof.OwnershipPlan
import Proof.Surface

/-! Checked elaboration of resource-valued local definitions in finite endpoints.
    The preserved input contains the source spellings. The target uses ordinary
    releases at their original host operands. -/
namespace Koto.OwnedSurface

open Sequence (Kind Resource Ty)
open LexicalOwnership (Term Schema)

inductive Line where
  | move (dst src : String)
  | release (src : String)
  | send (v : Surface.Expr)
  | recv (ty : Ty) (binder : Option String)
  | define (name : String) (v : Surface.Expr)
  | close

inductive Source where
  | ret (v : Surface.Expr)
  | seq (line : Line) (next : Source)
  | branch (test : Surface.Expr) (yes no : Source)

/-- Syntactic arms, including arms eliminated by subsequent Boolean specialization. -/
inductive Paths (α : Type) where
  | leaf (result : α)
  | branch (yes no : Paths α)

def Paths.map (f : α → β) : Paths α → Paths β
  | .leaf x => .leaf (f x)
  | .branch y n => .branch (y.map f) (n.map f)

def Paths.select : Paths α → List Bool → Option α
  | .leaf a, [] => some a
  | .branch y _, true::rest => y.select rest
  | .branch _ n, false::rest => n.select rest
  | _, _ => none

/-- Physical release sequence read from the proposed ordinary surface program. -/
def releases : Surface.Program → Paths (List Resource)
  | .pure _ => .leaf []
  | .action (.release r) p => (releases p).map (r :: ·)
  | .action _ p | .send _ p | .define _ _ p | .receive _ _ p => releases p
  | .branch _ y n => .branch (releases y) (releases n)

def validates (s : Schema) : Paths (Term .unit) → Paths (List Resource) → Bool
  | .leaf e, .leaf word => ((OwnershipPlan.compile e s).map (·.releases)) == some word
  | .branch l r, .branch u v => validates s l u && validates s r v
  | _, _ => false

theorem validates_path {s : Schema} {source : Paths (Term .unit)} {wire : Paths (List Resource)}
    (ok : validates s source wire = true) (selected : source.select route = some e) :
    ∃ p, OwnershipPlan.compile e s = some p ∧ wire.select route = some p.releases := by
  induction source generalizing wire route with
  | leaf term =>
    cases wire with
    | leaf word =>
      cases route with
      | nil =>
        cases Option.some.inj selected
        obtain ⟨p,h,same⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
        exact ⟨p,h,congrArg some same.symm⟩
      | cons => cases selected
    | branch => cases ok
  | branch l r yl nr =>
    cases wire with
    | leaf => cases ok
    | branch u v =>
      have both := Bool.and_eq_true_iff.mp ok
      cases route with
      | nil => cases selected
      | cons b tail =>
        cases b with
        | false => exact nr (wire:=v) (route:=tail) both.2 selected
        | true => exact yl (wire:=u) (route:=tail) both.1 selected

structure Binding where
  slot : Nat
  physical : Resource

/-- Scalar bindings reserve their names as well. The lexical checker consumes
    moves on each arm, while this environment remembers the original declarations. -/
abbrev Env := List (String × Option Binding)
abbrev Inputs := List (String × Kind)

def inputEnv (ds : Inputs) : Env :=
  ds.zipIdx.map (fun ((name,k),i) => (name,some ⟨i,⟨k,i⟩⟩))

def schema (ds : Inputs) : Schema := ds.zipIdx.map (fun ((_,k),i) => (i,k))

private def bindName (env : Env) (name : String) (b : Option Binding) : Option Env :=
  if (env.lookup name).isSome then none else some ((name,b)::env)

/-- Effect of one admitted line on names, ordinary code and lexical ownership. -/
structure Frame where
  env : Env
  surface : Surface.Program → Surface.Program
  lexical : Term .unit → Term .unit := id

def openLine (env : Env) : Line → Option Frame
  | .move dst src => do
    let b ← (env.lookup src).join
    let slot := env.length
    let next ← bindName env dst (some ⟨slot,b.physical⟩)
    return ⟨next,id,fun body => .bind (.handle (k:=b.physical.kind) slot) (.get b.slot) body⟩
  | .release name => do
    let b ← (env.lookup name).join
    return ⟨env, .action (.release b.physical),
      fun body => .bind .unit (.release (.get (k:=b.physical.kind) b.slot)) body⟩
  | .send v => some { env, surface := .send v }
  | .recv t (some x) => do return { env := ← bindName env x none, surface := .receive t x }
  | .recv t none => some { env, surface := .action (.recv t) }
  | .define x v => do return { env := ← bindName env x none, surface := .define x v }
  | .close => some { env, surface := .action .close }

theorem openLine_surface (opened : openLine env l = some f) :
    match l with
    | .move .. => f.surface = id
    | .release _ => ∃ r, f.surface = Surface.Program.action (.release r)
    | .send e => f.surface = Surface.Program.send e
    | .recv ty none => f.surface = Surface.Program.action (.recv ty)
    | .recv ty (some n) => f.surface = Surface.Program.receive ty n
    | .define n e => f.surface = Surface.Program.define n e
    | .close => f.surface = Surface.Program.action .close := by
  cases l with
  | move dst src =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp opened
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj result; rfl
  | release src =>
    obtain ⟨b,_,result⟩ := Option.bind_eq_some_iff.mp opened
    cases Option.some.inj result; exact ⟨b.physical,rfl⟩
  | define n e =>
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp opened
    cases Option.some.inj result; rfl
  | recv ty x =>
    cases x with
    | none => cases Option.some.inj opened; rfl
    | some n =>
      obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp opened
      cases Option.some.inj result; rfl
  | send | close => cases Option.some.inj opened; rfl

structure Candidate where
  program : Surface.Program
  ownership : Paths (Term .unit)

def resolve (env : Env) : Source → Option Candidate
  | .ret v => some ⟨.pure v,.leaf .unit⟩
  | .branch test yes no => do
    let y ← resolve env yes
    let n ← resolve env no
    return ⟨.branch test y.program n.program,.branch y.ownership n.ownership⟩
  | .seq line rest => do
    let f ← openLine env line
    let tail ← resolve f.env rest
    return ⟨f.surface tail.program,tail.ownership.map f.lexical⟩

/-- The ordinary source is usable only after the independent lexical compiler
    validates every arm, its scope exits and its physical release operands. -/
def elaborate (ds : Inputs) (source : Source) : Option Surface.Program :=
  if (ds.map Prod.fst).Nodup then do
    let c ← resolve (inputEnv ds) source
    if validates (schema ds) c.ownership (releases c.program) then some c.program else none
  else none

theorem elaborated_paths (ok : elaborate ds source = some core) :
    ∃ tree, resolve (inputEnv ds) source = some ⟨core,tree⟩ ∧
      ∀ route e, tree.select route = some e → ∃ p, OwnershipPlan.compile e (schema ds) = some p ∧
        (releases core).select route = some p.releases := by
  cases resolved : resolve (inputEnv ds) source with
  | none => simp [elaborate,resolved] at ok
  | some c =>
    obtain ⟨program,tree⟩ := c
    by_cases fresh : (ds.map Prod.fst).Nodup <;>
      by_cases passed : validates (schema ds) tree (releases program) = true <;>
      simp [elaborate,resolved,fresh,passed] at ok
    subst core
    exact ⟨tree,rfl,fun _ _ selected => validates_path passed selected⟩


/-- Lexical environment after one source line has been admitted. -/
def bindingEnv (env : Env) (l : Line) : Option Env := (openLine env l).map Frame.env

/-- Project the ordinary endpoint independently of its lexical proof tree. -/
def programAt (env : Env) (p : Source) : Option Surface.Program := (resolve env p).map Candidate.program

theorem program_seq (env : Env) (l : Line) (p : Source) :
    programAt env (.seq l p) = (openLine env l).bind
      (fun f => (programAt f.env p).map f.surface) := by
  cases h : openLine env l with
  | none => simp [programAt,resolve,h]
  | some f => cases ht : resolve f.env p <;> simp [programAt,resolve,h,ht]

theorem binding_define (env : Env) (name : String) (a b : Surface.Expr) :
    bindingEnv env (.define name a) = bindingEnv env (.define name b) := by
  cases h : bindName env name none <;> simp [bindingEnv,openLine,h]

theorem program_move (env : Env) (dst src : String) (p : Source) :
    programAt env (.seq (.move dst src) p) =
      (bindingEnv env (.move dst src)).bind (fun next => programAt next p) := by
  cases h : (env.lookup src).join with
  | none => simp [programAt,resolve,openLine,bindingEnv,h]
  | some b =>
    cases h' : bindName env dst (some ⟨env.length,b.physical⟩) with
    | none => simp [programAt,resolve,openLine,bindingEnv,h,h']
    | some next => cases ht : resolve next p <;> simp [programAt,resolve,openLine,bindingEnv,h,h',ht]

theorem program_define (env : Env) (name : String) (e : Surface.Expr) (p : Source) :
    programAt env (.seq (.define name e) p) =
      (bindingEnv env (.define name e)).bind (fun next => (programAt next p).map (.define name e)) := by
  cases h : bindName env name none with
  | none => simp [programAt,resolve,openLine,bindingEnv,h]
  | some next => cases ht : resolve next p <;> simp [programAt,resolve,openLine,bindingEnv,h,ht]

theorem program_branch (env : Env) (t : Surface.Expr) (y n : Source) :
    programAt env (.branch t y n) = (do
      let a ← programAt env y
      let b ← programAt env n
      return .branch t a b) := by
  cases hy : resolve env y <;> cases hn : resolve env n <;> simp [programAt,resolve,hy,hn]

/-- The spelling of each owner and binder on a source path. A pure
    definition reserves its name independently of its right-hand side. -/
def Line.ownershipLine : Line → Line
  | .define name _ => .define name (.literal .unit)
  | l => l

def word : Source → List Bool → Option (List Line)
  | .ret _, [] => some []
  | .seq l p, path => (word p path).map (l.ownershipLine :: ·)
  | .branch _ y _, true::path => word y path
  | .branch _ _ n, false::path => word n path
  | _, _ => none

private theorem select_map (tree : Paths α) (f : α → β) (path : List Bool) :
    (tree.map f).select path = (tree.select path).map f := by
  induction tree generalizing path with
  | leaf => cases path <;> rfl
  | branch l r il ir =>
    cases path with
    | nil => rfl
    | cons b bs => cases b <;> first | exact il _ | exact ir _

private def terminal : Surface.Program := .pure (.literal .unit)

private def produced (f : Frame) : List Resource :=
  ((releases (f.surface terminal)).select []).getD []

def runWord (env : Env) : List Line → Option (Term .unit × List Resource)
  | [] => some (.unit,[])
  | l::ls => do
    let f ← openLine env l
    let (t,rs) ← runWord f.env ls
    return (f.lexical t,produced f ++ rs)

private theorem open_word {env : Env} {l : Line} {f : Frame} (ok : openLine env l = some f) :
    ∃ g, openLine env l.ownershipLine = some g ∧ g.env = f.env ∧ g.lexical = f.lexical ∧
      ∀ p route, (releases (f.surface p)).select route =
        ((releases p).select route).map (produced g ++ ·) := by
  cases l with
  | move dst src =>
    cases h : (env.lookup src).join with
    | none => simp [openLine,h] at ok
    | some b =>
      cases h' : bindName env dst (some ⟨env.length,b.physical⟩) <;>
        simp [openLine,h,h'] at ok
      subst f
      refine ⟨_,by simp [Line.ownershipLine,openLine,h,h'],rfl,rfl,?_⟩
      simp [produced,terminal,releases,Paths.select]
  | release src =>
    cases h : (env.lookup src).join <;> simp [openLine,h] at ok
    subst f
    refine ⟨_,by simp [Line.ownershipLine,openLine,h],rfl,rfl,?_⟩
    simp [produced,terminal,releases,Paths.select,Paths.map,select_map]
  | define name v =>
    cases h : bindName env name none <;> simp [openLine,h] at ok
    subst f
    refine ⟨{env := _,surface := .define name (.literal .unit)},by simp [Line.ownershipLine,openLine,h],rfl,rfl,?_⟩
    simp [produced,terminal,releases,Paths.select]
  | recv ty x =>
    cases x with
    | none =>
      cases Option.some.inj ok
      refine ⟨_,rfl,rfl,rfl,?_⟩
      simp [produced,terminal,releases,Paths.select]
    | some x =>
      cases h : bindName env x none <;> simp [openLine,h] at ok
      subst f
      refine ⟨_,by simp [Line.ownershipLine,openLine,h],rfl,rfl,?_⟩
      simp [produced,terminal,releases,Paths.select]
  | send v | close =>
    cases Option.some.inj ok
    refine ⟨_,rfl,rfl,rfl,?_⟩
    simp [produced,terminal,releases,Paths.select]

private theorem word_of_resolve {env : Env} {src : Source} {c : Candidate}
    (h : resolve env src = some c) (atPath : word src path = some w) :
    ∃ e rs, runWord env w = some (e,rs) ∧ c.ownership.select path = some e ∧
      (releases c.program).select path = some rs := by
  induction src generalizing env c path w with
  | ret v =>
    cases path with
    | nil => cases Option.some.inj h; cases Option.some.inj atPath; exact ⟨_,_,rfl,rfl,rfl⟩
    | cons => cases atPath
  | seq l rest ih =>
    obtain ⟨f,hf,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,ht,eq⟩ := Option.bind_eq_some_iff.mp hr
    cases Option.some.inj eq
    obtain ⟨g,hg,ge,gl,release⟩ := open_word hf
    obtain ⟨ls,hw,rfl⟩ := Option.map_eq_some_iff.mp atPath
    obtain ⟨e,rs,done,tree,wordEq⟩ := ih ht hw
    exact ⟨f.lexical e,produced g ++ rs,by simp [runWord,hg,ge,done,gl],by simp [select_map,tree],
      by simpa [wordEq] using release tail.program path⟩
  | branch t y n iy ino =>
    obtain ⟨cy,hy,hn⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cn,hno,eq⟩ := Option.bind_eq_some_iff.mp hn
    cases Option.some.inj eq
    cases path with
    | nil => cases atPath
    | cons b bs =>
      cases b with
      | false => exact ino (path:=bs) (c:=cn) hno atPath
      | true => exact iy (path:=bs) (c:=cy) hy atPath

/-- Every syntactic route has a certified physical release word, including
    a route excluded by later scalar specialization. -/
theorem accepted_word (ok : elaborate ds p = some core) (route : word p path = some w) :
    ∃ e rs plan, runWord (inputEnv ds) w = some (e,rs) ∧
      OwnershipPlan.compile e (schema ds) = some plan ∧ plan.releases = rs := by
  obtain ⟨tree,h,all⟩ := elaborated_paths ok
  obtain ⟨e,rs,run,sel,rsel⟩ := word_of_resolve h route
  obtain ⟨plan,hp,trace⟩ := all path e sel
  exact ⟨e,rs,plan,run,hp,Option.some.inj (trace.symm.trans rsel)⟩


private theorem absent_word {src : Source} {env : Env} {c : Candidate}
    (ok : resolve env src = some c) (missing : word src path = none) :
    c.ownership.select path = none ∧ (releases c.program).select path = none := by
  induction src generalizing env c path with
  | ret e =>
    cases Option.some.inj ok
    cases path with
    | nil => cases missing
    | cons => exact ⟨rfl,rfl⟩
  | seq l p ih =>
    obtain ⟨f,hf,hr⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,ht,eq⟩ := Option.bind_eq_some_iff.mp hr
    cases Option.some.inj eq
    obtain ⟨_,_,_,_,release⟩ := open_word hf
    have no : word p path = none := by simpa [word] using missing
    obtain ⟨a,b⟩ := ih ht no
    exact ⟨by simp [select_map,a],by simpa [b] using release tail.program path⟩
  | branch t y n iy ino =>
    obtain ⟨cy,hy,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cn,hn,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    cases path with
    | nil => exact ⟨rfl,rfl⟩
    | cons bit bs => cases bit with
      | false => exact ino (c:=cn) (path:=bs) hn missing
      | true => exact iy (c:=cy) (path:=bs) hy missing

private def validAt (s : Schema) : Option (Term .unit) → Option (List Resource) → Prop
  | some e, some w => (OwnershipPlan.compile e s).map (·.releases) = some w
  | none,none => True
  | _,_ => False

private theorem validates_of_paths {s : Schema} (a : Paths (Term .unit)) (b : Paths (List Resource))
    (all : ∀ path, validAt s (a.select path) (b.select path)) : validates s a b = true := by
  induction a generalizing b with
  | leaf e =>
    cases b with
    | leaf rs => exact beq_iff_eq.mpr (all [])
    | branch => exact False.elim (all [])
  | branch y n iy ino =>
    cases b with
    | leaf => exact False.elim (all [])
    | branch u v =>
      exact Bool.and_eq_true_iff.mpr ⟨iy u (fun bs => all (true::bs)),ino v (fun bs => all (false::bs))⟩

theorem inputs_nodup (ok : elaborate ds p = some core) : (ds.map Prod.fst).Nodup := by
  by_cases h : (ds.map Prod.fst).Nodup
  · exact h
  · simp [elaborate,h] at ok

/-- All-path lexical derivations suffice for admission of the independently
    resolved ordinary code, including branches unreachable under a constant test. -/
theorem elaborate_of_words (fresh : (ds.map Prod.fst).Nodup)
    (ordinary : programAt (inputEnv ds) p = some core)
    (all : ∀ path w, word p path = some w →
      ∃ e rs plan, runWord (inputEnv ds) w = some (e,rs) ∧
        OwnershipPlan.compile e (schema ds) = some plan ∧ plan.releases = rs) :
    elaborate ds p = some core := by
  obtain ⟨c,resolved,rfl⟩ := Option.map_eq_some_iff.mp ordinary
  have valid : validates (schema ds) c.ownership (releases c.program) = true := by
    apply validates_of_paths
    intro path
    cases h : word p path with
    | none =>
      obtain ⟨a,b⟩ := absent_word resolved h
      simp [a,b,validAt]
    | some w =>
      obtain ⟨e,rs,run,sel,rsel⟩ := word_of_resolve resolved h
      obtain ⟨term,wire,plan,other,hp,agree⟩ := all path w h
      rw [run] at other
      cases Option.some.inj other
      simp [sel,rsel,validAt,hp,agree]
  simp [elaborate,fresh,resolved,valid]

end Koto.OwnedSurface
