import Proof.SurfaceContext

/-! Recover a typed source continuation without reinstalling a previous
    graph. Only the committed polls determine where to look in the syntax.
    The owner and worker still check the entire history. -/
namespace Koto.Surface

open BranchExecution (Event)
open Branch (Reply)
open Sequence (State Result)
open ClosedContinuation (project)

def commits (r : Reply) : List Bool :=
  if r.observation.control = .ok then [r.value] else []

def answers (es : List Event) : List Bool :=
  (es.flatMap Event.replies).flatMap commits

/-- Follow one path, evaluating local definitions and tests through to
    the next action or return. Call this on admitted histories only. -/
def recover : Program → Env → List Bool → Option (Program × Env)
  | .define x e p, env, bits => (e.eval env).bind fun v => recover p ((x,v) :: env) bits
  | .branch e yes no, env, bits => (e.eval env).bind fun
    | .bool true => recover yes env bits
    | .bool false => recover no env bits
    | .unit => none
  | .action _ p, env, _ :: bits | .send _ p, env, _ :: bits => recover p env bits
  | .receive .bool x p, env, b :: bits => recover p ((x,.bool b) :: env) bits
  | .receive .unit x p, env, _ :: bits => recover p ((x,.unit) :: env) bits
  | .pure _, _, _ :: _ => none
  | p, env, [] => some (p,project p env)

variable {c d : Config} {es : List Event} {out : Result} {reserved : List String}

theorem Step.recover_eq (step : Step c r d) (bits : List Bool) :
    recover c.program c.env (commits r ++ bits) = recover d.program d.env bits := by
  induction step with
  | action | send | unit | bool => rfl
  | wait _ pending | defineWait _ pending => simp [commits,pending]
  | defineOk ev _ _ ih => simpa only [recover,ev,Option.bind_some] using ih
  | @branch b _ _ _ _ _ _ _ ev _ ih =>
    cases b <;> simpa [recover,ev] using ih

theorem History.recover_eq (path : History loans c l es d k) (bits : List Bool) :
    recover c.program c.env (answers es ++ bits) = recover d.program d.env bits := by
  induction path with
  | nil => exact rfl
  | host _ _ _ ih => exact ih
  | poll _ step _ _ ih =>
    simp only [answers,List.flatMap_cons,Event.replies,List.cons_append,List.nil_append,
      List.append_assoc] at *
    exact (step.recover_eq _).trans ih

open SharedReceive (reads readsExpr)

private theorem eval_filter (e : Expr) (env : Env) (keep : String → Bool)
    (cover : ∀ x, readsExpr e x = true → keep x = true) :
    e.eval (env.filter fun a => keep a.1) = e.eval env := by
  apply Option.map_injective (f := Branch.Program.pure) (by intro v w eq; cases eq; rfl)
  apply SharedReceive.specialize_congr (.pure e)
  intro x use
  simp [lookup_filter,cover x use]

private theorem extend_filter {env : Env} (fresh : lookupType key (scope env) = none)
    (v : Sequence.Value) (keep : String → Bool) :
    ((key,v) :: env).filter (fun e => key == e.1 || keep e.1) =
      (key,v) :: env.filter (fun e => keep e.1) := by
  rw [lookup_scope,Option.map_eq_none_iff] at fresh
  simp only [List.filter_cons,beq_self_eq_true,Bool.true_or,↓reduceIte]
  congr 1
  induction env with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨name,value⟩ := pair
    by_cases eq : key = name
    · simp [lookup,eq] at fresh
    · simp [List.filter_cons,eq,ih (by simpa [lookup,eq] using fresh)]

private theorem recover_filter {p : Program} {env : Env} {bits : List Bool}
    (typed : Typed reserved (scope env) p s out)
    (keep : String → Bool) (cover : ∀ x, reads p x = true → keep x = true) :
    recover p (env.filter fun a => keep a.1) bits = recover p env bits := by
  have done {env : Env} {keep : String → Bool} (q : Program) (covers : ∀ x, reads q x = true → keep x = true) :
      project q (env.filter fun a => keep a.1) = project q env := by
    unfold project
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    cases h : reads q a.1 with
    | false => rfl
    | true => simp [covers a.1 h]
  induction p generalizing s env bits keep with
  | pure =>
    cases bits <;> simp [recover,done _ cover]
  | action a p ih =>
    cases typed with
    | action _ body =>
      cases bits with
      | nil => simp [recover,done _ cover]
      | cons => exact ih body keep cover
  | send e p ih =>
    cases typed with
    | send _ _ body =>
      cases bits with
      | nil => simp [recover,done _ cover]
      | cons =>
        exact ih body keep (fun x h => cover x (by simp [reads,h]))
  | receive ty key p ih =>
    cases typed with
    | receive fresh _ body =>
      cases bits with
      | nil => simp [recover,done _ cover]
      | cons bit rest =>
        have sub : ∀ x, reads p x = true → (key == x || keep x) = true := by
          intro x hx
          by_cases eq : key = x
          · simp [eq]
          · simp [cover x (by simp [reads,eq,hx])]
        cases ty <;> simp only [recover,← extend_filter fresh.2]
        · exact ih (env := (key,.unit) :: env) body _ sub
        · exact ih (env := (key,.bool bit) :: env) body _ sub
  | define key e p ih =>
    cases typed with
    | define fresh expr body =>
      obtain ⟨v,ev,kind⟩ := Expr.eval_typed expr (scope_models _)
      cases kind
      have eq := eval_filter e env keep (fun x h => cover x (by simp [reads,h]))
      simp only [recover,eq,ev,Option.bind_some,← extend_filter fresh.2]
      refine ih (env := (key,v) :: env) body (fun x => key == x || keep x) ?_
      intro x hx
      by_cases same : key = x
      · simp [same]
      · simp [cover x (by simp [reads,hx,same])]
  | branch e yes no iy ino =>
    cases typed with
    | branch _ left right =>
      have eq := eval_filter e env keep (fun x h => cover x (by simp [reads,h]))
      simp only [recover,eq]
      cases e.eval env with
      | none => rfl
      | some v =>
        cases v with
        | unit => rfl
        | bool bit =>
          cases bit
          · exact ino right keep (fun x h => cover x (by simp [reads,h]))
          · exact iy left keep (fun x h => cover x (by simp [reads,h]))

private theorem focus {b : Branch.Program} (ok : Checked reserved out c)
    (sp : Specializes c.program c.env b) :
    ∃ p env, recover c.program c.env [] = some (p,env) ∧
      Local reserved out ⟨p,env,c.state⟩ ∧ Specializes p env b ∧
      ∀ bits, recover p env bits = recover c.program c.env bits := by
  obtain ⟨p,env,s⟩ := c
  suffices ∀ q ρ, Typed reserved (scope ρ) q s out → Specializes q ρ b →
      ∃ next vs, recover q ρ [] = some (next,vs) ∧
        Local reserved out ⟨next,vs,s⟩ ∧ Specializes next vs b ∧
        ∀ bits, recover next vs bits = recover q ρ bits from this p env ok.2 sp
  intro q
  induction q with
  | define x e q ih =>
    intro ρ typed rel
    cases typed with
    | define _ expr tail =>
      cases rel with
      | define eval next =>
        obtain ⟨_,same,kind⟩ := Expr.eval_typed expr (scope_models _)
        cases Option.some.inj (same.symm.trans eval)
        cases kind
        simp only [recover,eval,Option.bind_some]
        exact ih _ tail next
  | branch e y n iy ino =>
    intro ρ typed rel
    cases typed with
    | branch _ yes no =>
      cases rel with
      | @branch bit _ _ _ _ _ eval arm =>
        cases bit <;> simp only [recover,eval,Option.bind_some]
        · exact ino ρ no arm
        · exact iy ρ yes arm
  | pure | action | send | receive =>
    intro ρ typed rel
    exact ⟨_,_,by simp [recover],Checked.project (c := ⟨_,ρ,s⟩) ⟨ok.1,typed⟩,
      specialize_sound ((ClosedContinuation.project_eq _ _).trans (specialize_complete rel)),
      fun _ => recover_filter typed _ (fun _ h => h)⟩

/-- The state argument is supplied by replay, never inferred from the bits. -/
def checkpoint (c : Config) (es : List Event) (after : State) : Option Config :=
  (recover c.program c.env (answers es)).map fun (p,env) => ⟨p,env,after⟩

theorem History.checkpoint (path : History loans c l es d k) (ok : Checked reserved out c)
    (sp : Specializes d.program d.env b) :
    ∃ point, Surface.checkpoint c es d.state = some point ∧ point.state = d.state ∧
      Local reserved out point ∧ Specializes point.program point.env b := by
  obtain ⟨p,env,found,small,same,_⟩ := focus (path.preserves ok) sp
  have followed := path.recover_eq []
  rw [List.append_nil,found] at followed
  exact ⟨⟨p,env,d.state⟩,by simp [Surface.checkpoint,followed],rfl,small,same⟩

/-- Restarting from the smaller environment reconstructs exactly the
    same syntax and values as replaying the whole prefix. Only the first
    segment must be admitted for this equality of partial computations. -/
theorem History.checkpoint_append (path : History loans c l es d k) (ok : Checked reserved out c)
    (found : Surface.checkpoint c es d.state = some point) (later : List Event) (after : State) :
    Surface.checkpoint point later after = Surface.checkpoint c (es ++ later) after := by
  obtain ⟨_,sp⟩ := (path.preserves ok).2.specializable (scope_models _)
  obtain ⟨_,_,first,_,_,rest⟩ := focus (path.preserves ok) sp
  have eq := path.recover_eq []
  rw [List.append_nil,first] at eq
  rw [Surface.checkpoint,eq,Option.map_some] at found
  cases Option.some.inj found
  have append : answers (es ++ later) = answers es ++ answers later := by
    simp [answers]
  simp only [Surface.checkpoint,append,path.recover_eq,rest]

/-- The compacted source sees all and only the same futures, with the
    same session, inventory and owner. No host freedom premise is needed. -/
theorem History.futures (path : History loans c l es d k) (ok : Checked reserved out c)
    (found : Surface.checkpoint c es d.state = some point) :
    Observes loans d k later f s ledger ↔ Observes loans point k later f s ledger := by
  obtain ⟨_,sp⟩ := (path.preserves ok).2.specializable (scope_models _)
  obtain ⟨_,eq,state,_,same⟩ := path.checkpoint ok sp
  cases Option.some.inj (eq.symm.trans found)
  rw [sp.observations,same.observations,state]

open Installed (Ready Slots)
open LiveRevision (Cursor Plan)

variable {slots : Slots} {src dst : Cursor} {l : Lifetime.State}

structure Restored (reserved : List String) (out : Result) (slots : Slots)
    (start : Config) (es : List Event) (u : BranchExecution.State) (src : Cursor)
    (point : Config) : Prop extends Local reserved out point where
  found : checkpoint start es u.source.state = some point
  state : point.state = u.source.state
  specialized : Specializes point.program point.env u.source.program
  cut : Cut slots out point u.lifetime src
  append : ∀ later after,
    checkpoint point later after = checkpoint start (es ++ later) after

/-- Restart directly at a recorded instruction. The source proof retains
    no previous environment, worker table or earlier trace as a premise
    of the next cut. -/
theorem recorded {u : BranchExecution.State}
    (ok : Checked reserved out c) (sp : Specializes c.program c.env b)
    (run : BranchExecution.Run loans ⟨⟨b,c.state⟩,l⟩ es u)
    (ready : Ready slots code pc u out) :
    ∃ point, Restored reserved out slots c es u ⟨code,pc⟩ point := by
  obtain ⟨_,_,path,last⟩ := Specializes.history run sp
  obtain ⟨point,eq,state,small,same⟩ := path.checkpoint ok last
  refine ⟨point,small,eq,state,same,⟨_,_,same,rfl,?_⟩,path.checkpoint_append ok eq⟩
  rw [state]
  exact ready

/-- Extract the named continuation by computation from an accepted prefix. -/
def restore {u : BranchExecution.State}
    (proof : ∃ point, Restored reserved out slots c es u src point) :
    { point // Restored reserved out slots c es u src point } :=
  let found : (checkpoint c es u.source.state).isSome :=
    Option.isSome_iff_exists.mpr (proof.imp fun _ h => h.found)
  ⟨(checkpoint c es u.source.state).get found,by
    obtain ⟨point,ok⟩ := proof
    have eq := Option.some.inj ((Option.some_get found).trans ok.found)
    exact eq.symm ▸ ok⟩

/-- A new checkpoint remains usable across an arbitrary plan, including
    declined changes and owner events after the source returns. -/
theorem Cut.restart (cut : Cut slots out c l src) (ok : Checked reserved out c)
    (plan : Plan src.code es) (played : plan.play slots src.pc = some dst)
    (record : Installed.replay loans (owner c l) es = some h) :
    ∃ point, checkpoint c es point.state = some point ∧ owner point h.ledger = h ∧
      Local reserved out point ∧ Cut slots out point h.ledger dst := by
  obtain ⟨d,k,path,rfl,b,q,sp,eq,ready⟩ := cut.backward plan played record
  obtain ⟨point,found,state,small,same⟩ := path.checkpoint ok sp
  refine ⟨point,by rw [state]; exact found,?_,small,b,q,same,eq,?_⟩
  · simp [owner,state]
  · rw [state]
    exact ready

end Koto.Surface
