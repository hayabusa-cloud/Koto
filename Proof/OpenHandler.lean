import Proof.EffectHandler

/-! Finite handler bodies in an open value context. A neutral operation
    extends the context with its formal answer. Its tail is syntax even
    when that answer type is empty. -/
namespace Koto.OpenHandler
open Sequence (Action Value State Result)
open EffectHandler (Tree Mode Post)

inductive Frames (Op : Type) (Answer : Op → Type) : Type → Type → Type 1 where
  | ret (value : E → X) : Frames Op Answer E X
  | act (action : E → Action) (tail : Frames Op Answer E X) : Frames Op Answer E X
  | recv (tail : Frames Op Answer (E × Bool) X) : Frames Op Answer E X
  | ask (op : Op) (tail : Frames Op Answer (E × Answer op) X) : Frames Op Answer E X
  | branch (test : E → Bool) (yes no : Frames Op Answer E X) : Frames Op Answer E X
  /-- A checked clause exit. A failed exit retains the code to which it belongs. -/
  | guard (permitted : Bool) (tail : Frames Op Answer E X) : Frames Op Answer E X

variable {Op : Type} {Answer : Op → Type}
local notation "F" => Frames Op Answer

def rename (f : D → E) : F E X → F D X
  | .ret v => .ret (v ∘ f)
  | .act a p => .act (a ∘ f) (rename f p)
  | .recv p => .recv (rename (Prod.map f id) p)
  | .ask o p => .ask o (rename (Prod.map f id) p)
  | .branch b p q => .branch (b ∘ f) (rename f p) (rename f q)
  | .guard ok p => .guard ok (rename f p)

/-- Feed the result of the saved body to its caller. -/
def seq (p : F E X) (q : F X Y) : F E Y :=
  match p with
  | .ret v => rename v q
  | .act a t => .act a (seq t q)
  | .recv t => .recv (seq t q)
  | .ask o t => .ask o (seq t q)
  | .branch b t u => .branch b (seq t q) (seq u q)
  | .guard ok t => .guard ok (seq t q)

/-- Identity of the open frames. Both arms of an unresolved source branch
    must be droppable. A forwarded question retains its symbolic tail. -/
def quiet : F E X → Bool
  | .ret _ => true
  | .act .. | .recv _ => false
  | .ask _ p => quiet p
  | .branch _ p q => quiet p && quiet q
  | .guard ok p => ok && quiet p

theorem quiet_rename (p : F E X) (f : D → E) : quiet (rename f p) = quiet p := by
  induction p generalizing D <;> simp_all [rename, quiet]

theorem quiet_seq (p : F E X) (q : F X Y) : quiet (seq p q) = (quiet p && quiet q) := by
  induction p <;> simp_all [seq, quiet, quiet_rename, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

def erase (p : F E X) (env : E) : Tree Op Answer X :=
  match p with
  | .ret v => .ret (v env)
  | .act a t => .act (a env) (erase t env)
  | .recv t => .recv fun b => erase t (env,b)
  | .ask o t => .ask o fun a => erase t (env,a)
  | .branch b t u => if b env then erase t env else erase u env
  | .guard _ t => erase t env

/-- Dispositions along the branches available to the caller. Host session
    and resource validity are checked by the existing endpoint rules. -/
def obligations (p : F E X) (env : E) : Prop :=
  match p with
  | .ret _ => True
  | .act _ t => obligations t env
  | .recv t => ∀ b, obligations t (env,b)
  | .ask _ t => ∀ a, obligations t (env,a)
  | .branch b t u => if b env then obligations t env else obligations u env
  | .guard ok t => ok = true ∧ obligations t env

theorem quiet_sound (p : F E X) (ok : quiet p = true) (env : E) (s : State) :
    obligations p env ∧ (erase p env).pre (fun _ last => last = s) s := by
  induction p with
  | ret => exact ⟨trivial,rfl⟩
  | act | recv => cases ok
  | ask _ _ ih => exact ⟨fun a => (ih ok (env,a)).1,fun a => (ih ok (env,a)).2⟩
  | branch b p q hp hq =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    cases eq : b env <;> simp [obligations,erase,eq,hp yes env,hq no env]
  | guard g p ih =>
    obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨good,(ih rest env).1⟩,(ih rest env).2⟩

theorem erase_rename (p : F E X) (f : D → E) (env : D) :
    erase (rename f p) env = erase p (f env) := by
  induction p generalizing D <;> simp_all [rename, erase, Prod.map]

theorem erase_seq (p : F E X) (q : F X Y) (env : E) :
    erase (seq p q) env = (erase p env).bind (erase q) := by
  induction p with
  | branch b t u ih jh => cases h : b env <;> simp [seq,erase,h,ih,jh]
  | recv t ih => exact congrArg Tree.recv (funext fun b => ih q (env,b))
  | _ => simp_all [seq,erase,erase_rename,Tree.bind]

theorem obligations_rename (p : F E X) (f : D → E) (env : D) :
    obligations (rename f p) env ↔ obligations p (f env) := by
  induction p generalizing D <;> simp_all [rename,obligations,Prod.map]

/-- The condition at each return reachable by supplying replies. -/
def allReturns (p : Tree Op Answer X) (P : X → Prop) : Prop :=
  match p with
  | .ret x => P x
  | .act _ t => allReturns t P
  | .recv t => ∀ b, allReturns (t b) P
  | .ask _ t => ∀ a, allReturns (t a) P

private theorem obligations_seq (p : F E X) (q : F X Y) (env : E) :
    obligations (seq p q) env ↔ obligations p env ∧ allReturns (erase p env) (obligations q) := by
  induction p with
  | branch b t u ih jh => cases h : b env <;> simp [seq,obligations,erase,h,ih,jh]
  | recv t ih => simp only [seq,obligations,erase,allReturns,ih,forall_and]
  | _ => simp_all [seq,obligations,obligations_rename,erase,allReturns,forall_and,and_assoc]

/-- Immediate one-shot clauses can stop or supply one answer. Their
    post-resume computation runs outside the selected delimiter. -/
inductive Choice (Op : Type) (Answer : Op → Type) (A Z Y : Type) : Type 1 where
  | stop (v : Y)
  | resume (answer : A) (after : Frames Op Answer Z Y)

structure Handler (Op : Type) (Answer : Op → Type) (X Y Z : Type) : Type 1 where
  onReturn : Frames Op Answer X Y
  clause : (op : Op) → Option (Choice Op Answer (Answer op) Z Y)

private def saved (m : Mode X Y Z) (raw : F E X) (under : F E Y) : F E Z :=
  match m with
  | .shallow => raw
  | .deep => under

def dispatch (choice : Choice Op Answer A Z Y) (tail : F (E × A) Z) : F E Y :=
  match choice with
  | .stop v => .guard (quiet tail) (.ret fun _ => v)
  | .resume a after => seq (rename (fun env => (env,a)) tail) after

/-- At a resume, the supplied answer selects the saved work. The caller's
    suffix contributes exactly its obligations at the returns of that work. -/
theorem resume_obligations (tail : F (E × A) Z) (a : A) (after : F Z Y) (env : E) :
    obligations (dispatch (.resume a after) tail) env ↔
      obligations tail (env,a) ∧ allReturns (erase tail (env,a)) (obligations after) := by
  simp only [dispatch,obligations_seq,obligations_rename,erase_rename]

def handle (m : Mode X Y Z) (h : Handler Op Answer X Y Z) (p : F E X) : F E Y :=
  match p with
  | .ret v => rename v h.onReturn
  | .act a t => .act a (handle m h t)
  | .recv t => .recv (handle m h t)
  | .ask o t =>
    match h.clause o with
    | none => .ask o (handle m h t)
    | some c => dispatch c (saved m t (handle m h t))
  | .branch b t u => .branch b (handle m h t) (handle m h u)
  | .guard ok t => .guard ok (handle m h t)

def Handler.tree (h : Handler Op Answer X Y Z) : EffectHandler.Handler Op Answer X Y Z where
  onReturn := erase h.onReturn
  clause o := (h.clause o).map fun c => .ret (match c with
    | .stop v => .stop v
    | .resume a after => .resume a (erase after))

/-- Open evidence affects admission only. Forwarding, reinstallation,
    host actions and returns all erase to the ordinary handler semantics. -/
theorem erase_handle (m : Mode X Y Z) (h : Handler Op Answer X Y Z) (p : F E X) (env : E) :
    erase (handle m h p) env = (EffectHandler.handle m h.tree (erase p env)).code := by
  induction p with
  | ret => exact erase_rename ..
  | act _ _ ih => exact congrArg (Tree.act _) (ih m h env)
  | recv _ ih => exact congrArg Tree.recv (funext fun b => ih m h (env,b))
  | branch b p q hp hq => cases eq : b env <;> simp [handle,erase,eq,hp,hq]
  | guard _ _ ih => exact ih m h env
  | ask o t ih =>
    cases hit : h.clause o with
    | none =>
      simp only [handle,hit,erase,EffectHandler.handle,Handler.tree,Option.map_none]
      exact congrArg (Tree.ask o) (funext fun a => ih m h (env,a))
    | some c =>
      cases c with
      | stop v => cases m <;> simp [handle,hit,dispatch,erase,EffectHandler.handle,Handler.tree] <;> rfl
      | resume a after =>
        cases m <;> simp [handle,hit,dispatch,erase,erase_seq,erase_rename,saved,EffectHandler.handle,
          Handler.tree,ih] <;> rfl

private def extractWith (result : X → Value) (p : F E X) (env : E) : Option Branch.Program :=
  match p with
  | .ret v => some (.pure (result (v env)))
  | .act a t => (extractWith result t env).map (.seq (a env))
  | .recv t => (extractWith result t (env,true)).bind fun y =>
      (extractWith result t (env,false)).map (.receive y)
  | .ask .. => none
  | .branch b t u => if b env then extractWith result t env else extractWith result u env
  | .guard ok t => if ok then extractWith result t env else none

/-- Extract through the checked path. A failed disposition or an unhandled
    operation prevents image construction, including before the first send. -/
def extract (p : F E Value) (env : E) := extractWith id p env

private theorem extractWith_iff (result : X → Value) (p : F E X) (env : E) (graph : Branch.Program) :
    extractWith result p env = some graph ↔ obligations p env ∧
      EffectHandler.endpoint ((erase p env).bind (fun x => .ret (result x))) = some graph := by
  induction p generalizing graph with
  | ret => simp [extractWith,obligations,erase,Tree.bind,EffectHandler.endpoint]
  | act a t ih =>
    simp only [extractWith,obligations,erase,Tree.bind,EffectHandler.endpoint,Option.map_eq_some_iff,ih]
    grind
  | recv t ih =>
    simp only [extractWith,obligations,erase,Tree.bind,EffectHandler.endpoint,
      Option.bind_eq_some_iff,Option.map_eq_some_iff,ih,Bool.forall_bool]
    grind
  | ask => simp [extractWith,obligations,erase,Tree.bind,EffectHandler.endpoint]
  | branch b t u ih jh => cases h : b env <;> simp [extractWith,obligations,erase,h,ih,jh]
  | guard ok t ih => cases ok <;> simp [extractWith,obligations,erase,ih]

theorem extract_iff (p : F E Value) (env : E) (graph : Branch.Program) :
    extract p env = some graph ↔
      obligations p env ∧ EffectHandler.endpoint (erase p env) = some graph := by
  have rightId (t : Tree Op Answer Value) : t.bind Tree.ret = t := by
    induction t with
    | recv k ih => exact congrArg Tree.recv (funext ih)
    | _ => simp_all [Tree.bind]
  simpa only [extract,id_eq,rightId] using extractWith_iff id p env graph

theorem endpoint_admission (p : F E Value) (env : E) (graph : Branch.Program)
    (closed : EffectHandler.endpoint (erase p env) = some graph) (s : State) (out : Result) :
    (extract p env = some graph ∧ Branch.Typed graph s out) ↔
      (obligations p env ∧ (erase p env).pre (fun v last => (⟨v.type,last⟩ : Result) = out) s) := by
  rw [extract_iff,closed,(EffectHandler.endpoint_exact ..).mp closed,EffectHandler.endpoint_pre]
  simp

/-- At a missed delimiter the outer handler inherits the entire inner
    computation, including its return clause and any earlier failed exits. -/
theorem stop_after_forward (m : Mode X Y Z) (inner : Handler Op Answer X Y Z)
    (outer : Handler Op Answer Y Value Y) (o : Op) (v : Value)
    (miss : inner.clause o = none) (hit : outer.clause o = some (.stop v))
    (t : F (E × Answer o) X) (env : E) :
    extract (handle .shallow outer (handle m inner (.ask o t))) env =
      if quiet (handle m inner t) then some (.pure v) else none := by
  simp [handle,miss,hit,saved,dispatch,extract,extractWith]

/-- No test of the instantiated operation tree can recover the open
    disposition at an unanswerable operation, even for a fixed handler. -/
theorem empty_separates (o : Op) (empty : Answer o → False)
    (h : Handler Op Answer Value Value Value) (v : Value)
    (hit : h.clause o = some (.stop v)) (a : Action) :
    ∃ p q : F Unit Value, erase p () = erase q () ∧
      extract (handle .shallow h p) () = some (.pure v) ∧
      extract (handle .shallow h q) () = none := by
  let t : F (Unit × Answer o) Value := .ret fun _ => v
  refine ⟨.ask o t,.ask o (.act (fun _ => a) t),?_,?_,?_⟩
  · exact congrArg (Tree.ask o) (funext fun answer => (empty answer).elim)
  · simp [handle,hit,dispatch,saved,extract,extractWith,quiet,t]
  · simp [handle,hit,dispatch,saved,extract,extractWith,quiet]

end Koto.OpenHandler
