import Proof.SurfaceExecution
import Proof.ClosedContinuation

/-! Source typing at a pause. The environment determines its own typing
    context. Removing a name must preserve typing even in an unchosen arm. -/
namespace Koto.Surface

open Sequence (Value State Result)
open Branch (Reply)
open SharedReceive (reads readsExpr)

def scope (env : Env) : Context := env.map fun (x,v) => (x,v.type)

theorem lookup_scope (x : String) (env : Env) :
    lookupType x (scope env) = (lookup x env).map Value.type := by
  induction env with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨y,v⟩ := pair
    unfold scope at *
    by_cases h : x = y <;> simp [lookupType,lookup,h,ih]

theorem scope_models (env : Env) : EnvModels env (scope env) := by
  intro x ty found
  rw [lookup_scope] at found
  exact Option.map_eq_some_iff.mp found

variable {reserved : List String} {out : Result} {c d : Config}

def Checked (reserved : List String) (out : Result) (c : Config) : Prop :=
  c.state.WF ∧ Typed reserved (scope c.env) c.program c.state out

theorem Step.preserves (step : Step c r d) (start : Checked reserved out c) :
    Checked reserved out d := by
  obtain ⟨wf,typed⟩ := start
  induction step with
  | action valid =>
    cases typed with
    | action planned tail =>
      cases planned.deterministic valid
      exact ⟨valid.preserves_wf wf,tail⟩
  | send eval valid =>
    cases typed with
    | send expr planned tail =>
      obtain ⟨_,same,kind⟩ := Expr.eval_typed expr (scope_models _)
      cases Option.some.inj (same.symm.trans eval)
      cases (send_valid planned kind).deterministic valid
      exact ⟨valid.preserves_wf wf,tail⟩
  | unit valid | bool valid =>
    cases typed with
    | receive _ planned tail =>
      cases planned.deterministic valid
      exact ⟨valid.preserves_wf wf,tail⟩
  | defineOk eval _ _ ih =>
    cases typed with
    | define _ expr tail =>
      obtain ⟨_,same,kind⟩ := Expr.eval_typed expr (scope_models _)
      cases Option.some.inj (same.symm.trans eval)
      cases kind
      exact ih wf tail
  | branch eval _ ih =>
    cases typed with
    | branch _ yes no => exact ih wf (by split <;> assumption)
  | wait | defineWait => exact ⟨wf,typed⟩

theorem History.preserves (path : History loans c l es d k) (start : Checked reserved out c) :
    Checked reserved out d := by
  induction path with
  | nil => exact start
  | host _ _ _ ih => exact ih start
  | poll _ step _ _ ih => exact ih (step.preserves start)

/-- The source always returns or has a well-typed next poll for each reply.
    The owner separately decides whether that poll may commit. -/
theorem Checked.progress (ok : Checked reserved out c) :
    (∃ v, Returns c.program c.env v ∧ out = ⟨v.type,c.state⟩) ∨
    (∃ a, inspect c.program c.env = some (.offered a) ∧
      ∀ r : Reply, ∃ d, Step c r d ∧ Checked reserved out d) := by
  obtain ⟨b,sp⟩ := ok.2.specializable (scope_models _)
  have ready := ok.2.specializes (scope_models _) sp
  have lift : ∀ r : Reply, (∃ q s, Branch.Step ⟨b,c.state⟩ r ⟨q,s⟩) →
      ∃ d, Step c r d ∧ Checked reserved out d := by
    rintro r ⟨_,_,step⟩
    obtain ⟨_,_,source,_⟩ := sp.source_step step
    exact ⟨_,source,source.preserves ok⟩
  cases ready with
  | pure => exact .inl ⟨_,sp.source_return,rfl⟩
  | seq valid _ =>
    refine .inr ⟨_,sp.inspect_eq,fun r => lift r ?_⟩
    rcases r with ⟨⟨_,ctrl⟩,_⟩
    by_cases ok : ctrl = .ok
    · subst ctrl; exact ⟨_,_,.commit valid⟩
    · exact ⟨_,_,.wait (by intro _ h; cases h) ok⟩
  | receive valid _ _ =>
    refine .inr ⟨_,sp.inspect_eq,fun r => lift r ?_⟩
    rcases r with ⟨⟨_,ctrl⟩,_⟩
    by_cases ok : ctrl = .ok
    · subst ctrl; exact ⟨_,_,.receive valid⟩
    · exact ⟨_,_,.wait (by intro _ h; cases h) ok⟩

/-- A smaller scope must agree at every use and keep every fresh name free. -/
private def Restricts (ctx dst : Context) (used : String → Bool) : Prop :=
  ∀ x, used x = true ∨ lookupType x ctx = none → lookupType x dst = lookupType x ctx

private theorem Restricts.sub (h : Restricts ctx dst f)
    (sub : ∀ x, g x = true → f x = true) : Restricts ctx dst g :=
  fun x test => h x (test.imp_left (sub x))

private theorem Restricts.bind (h : Restricts ctx dst (fun n => key != n && used n)) :
    Restricts ((key,t) :: ctx) ((key,t) :: dst) used := by
  intro x test
  by_cases eq : x = key
  · simp [lookupType,eq]
  · simp only [lookupType,eq,↓reduceIte] at test ⊢
    exact h x (test.imp_left (by simp [Ne.symm eq]))

private theorem Restricts.fresh (h : Restricts ctx dst f) (ok : Fresh reserved ctx x) :
    Fresh reserved dst x :=
  ⟨ok.1,(h x (.inr ok.2)).trans ok.2⟩

private theorem restrictExpr {e : Expr} (typed : e.infer ctx = some t)
    (h : Restricts ctx dst (readsExpr e)) : e.infer dst = some t := by
  induction e generalizing t with
  | literal => exact typed
  | var x => exact (h x (.inl (by simp [readsExpr]))).trans typed
  | choose test yes no it iy ino =>
    simp only [Expr.infer] at typed
    split at typed
    next ok =>
      cases typed
      have a := it ok.1 (h.sub (by intro x hx; simp [readsExpr,hx]))
      have b := iy ok.2.1 (h.sub (by intro x hx; simp [readsExpr,hx]))
      have c := ino ok.2.2 (h.sub (by intro x hx; simp [readsExpr,hx]))
      simp [Expr.infer,a,b,c]
    next => contradiction

private theorem restrictTyped (typed : Typed reserved ctx p s out)
    (h : Restricts ctx dst (reads p)) : Typed reserved dst p s out := by
  induction typed generalizing dst with
  | pure expr => exact .pure (restrictExpr expr h)
  | action valid _ ih => exact .action valid (ih h)
  | receive fresh valid _ ih => exact .receive (h.fresh fresh) valid (ih h.bind)
  | send expr valid _ ih =>
    exact .send (restrictExpr expr (h.sub (by intro x hx; simp [reads,hx]))) valid
      (ih (h.sub (by intro x hx; simp [reads,hx])))
  | define fresh expr _ ih =>
    exact .define (h.fresh fresh) (restrictExpr expr (h.sub (by intro x hx; simp [reads,hx])))
      (ih (Restricts.bind (h.sub (by intro x hx; simp only [reads,hx,Bool.or_true]))))
  | branch expr _ _ iy ino =>
    exact .branch (restrictExpr expr (h.sub (by intro x hx; simp [reads,hx])))
      (iy (h.sub (by intro x hx; simp [reads,hx])))
      (ino (h.sub (by intro x hx; simp [reads,hx])))

theorem lookup_filter (env : Env) (keep : String → Bool) (x : String) :
    lookup x (env.filter fun entry => keep entry.1) = if keep x then lookup x env else none := by
  induction env with
  | nil => simp [lookup]
  | cons pair tail ih =>
    obtain ⟨y,v⟩ := pair
    by_cases eq : x = y
    · subst y; cases h : keep x <;> simp [h,lookup,ih]
    · cases h : keep y <;> simp [h,lookup,eq,ih]

/-- The free names are exactly the least key set for rechecking this
    residual by deletion, even if specialization ignores some of them. -/
theorem Checked.recheck_iff (ok : Checked reserved out c) (keep : String → Bool) :
    infer reserved c.program (scope (c.env.filter fun e => keep e.1)) c.state = some out ↔
      ∀ x, reads c.program x = true → keep x = true := by
  constructor
  · intro check x used
    obtain ⟨t,found⟩ := ClosedContinuation.read_bound (infer_sound check) used
    by_cases present : keep x = true
    · exact present
    · simp [lookup_scope,lookup_filter,present] at found
  · intro all
    apply infer_complete
    apply restrictTyped ok.2
    intro x test
    rw [lookup_scope,lookup_filter]
    split
    · exact (lookup_scope x _).symm
    next missing =>
      exact (test.resolve_left fun used => missing (all x used)).symm

/-- A checkpoint carries exactly the scalar keys used by its source. -/
structure Local (reserved : List String) (out : Result) (c : Config) : Prop where
  checked : Checked reserved out c
  keys : ∀ x, (lookup x c.env).isSome = reads c.program x

theorem Checked.project (ok : Checked reserved out c) :
    Local reserved out {c with env := ClosedContinuation.project c.program c.env} := by
  refine ⟨⟨ok.1,infer_sound ((ok.recheck_iff (reads c.program)).mpr fun _ h => h)⟩,?_⟩
  intro x
  change (lookup x (ClosedContinuation.project c.program c.env)).isSome = reads c.program x
  rw [ClosedContinuation.project,lookup_filter]
  cases h : reads c.program x with
  | false => rfl
  | true =>
    obtain ⟨ty,bound⟩ := ClosedContinuation.read_bound ok.2 h
    obtain ⟨_,val,_⟩ := scope_models _ x ty bound
    simp [val]

theorem Local.minimal (locality : Local reserved out c) (keep : String → Bool) :
    infer reserved c.program (scope (c.env.filter fun e => keep e.1)) c.state = some out ↔
      ∀ x, (lookup x c.env).isSome → keep x = true := by
  simp only [locality.checked.recheck_iff,locality.keys]

end Koto.Surface
