import Proof.UnusedDefinitions

/-! A receive continuation can be shared across earlier replies that agree
on the names it still reads. Sends preceding that cut retain their values. -/
namespace Koto.ClosedContinuation

open Surface (Program Env Expr Specializes)

private theorem lookup_append {name env v} (h : Surface.lookup name env = some v) (extra : Env) :
    Surface.lookup name (env ++ extra) = some v := by
  induction env with
  | nil => contradiction
  | cons a tail ih =>
    rcases a with ⟨k,w⟩
    by_cases eq : name = k
    · simpa [Surface.lookup, eq] using h
    · simpa [Surface.lookup, eq] using ih (by simpa [Surface.lookup, eq] using h)

private theorem eval_append (e : Expr) {env v} (h : e.eval env = some v) (extra : Env) :
    e.eval (env ++ extra) = some v := by
  induction e generalizing v with
  | literal => exact h
  | var => exact lookup_append h extra
  | choose t yes no it iy ino =>
    cases ht : t.eval env with
    | none => simp [Expr.eval, ht] at h
    | some w =>
      cases w with
      | unit => simp [Expr.eval, ht] at h
      | bool bit =>
        cases bit
        · simpa [Expr.eval, it ht] using ino (by simpa [Expr.eval, ht] using h)
        · simpa [Expr.eval, it ht] using iy (by simpa [Expr.eval, ht] using h)

/-- Extending an environment at its tail preserves each successful
specialization, including the committed payload on either receive branch. -/
theorem extend {p env b} (h : Specializes p env b) (extra : Env) :
    Specializes p (env ++ extra) b := by
  induction h with
  | pure he => exact .pure (eval_append _ he extra)
  | action _ ih => exact .action ih
  | send he _ ih => exact .send (eval_append _ he extra) ih
  | define he _ ih => exact .define (eval_append _ he extra) ih
  | unit _ ih => exact .unit ih
  | bool _ _ iy ino => exact .bool iy ino
  | branch he _ ih => exact .branch (eval_append _ he extra) ih

inductive Prepared where
  | closed (body : Branch.Program)
  | openEnv (run : Env → Option Branch.Program)

def Prepared.apply : Prepared → Env → Option Branch.Program
  | .closed b, _ => some b
  | .openEnv f, env => f env

private theorem apply_open (f : Env → Option Branch.Program) (env : Env) :
    (Prepared.openEnv f).apply env = f env := rfl

private theorem expr_bound {ctx ty name} {e : Expr} (ok : e.infer ctx = some ty)
    (read : SharedReceive.readsExpr e name = true) : ∃ t, Surface.lookupType name ctx = some t := by
  induction e generalizing ty with
  | literal => contradiction
  | var key =>
    simp [SharedReceive.readsExpr] at read
    subst key
    exact ⟨ty, ok⟩
  | choose e y n ie iy ino =>
    simp only [Expr.infer] at ok
    split at ok
    next tests =>
      simp only [SharedReceive.readsExpr, Bool.or_eq_true] at read
      rcases read with (h | h) | h
      · exact ie tests.1 h
      · exact iy tests.2.1 h
      · exact ino tests.2.2 h
    next => contradiction

theorem read_bound {ctx p forbidden s out name} (typed : Surface.Typed forbidden ctx p s out)
    (read : SharedReceive.reads p name = true) : ∃ t, Surface.lookupType name ctx = some t := by
  induction typed with
  | pure he => exact expr_bound he read
  | action _ _ ih => exact ih read
  | send he _ _ ih =>
    simp only [SharedReceive.reads, Bool.or_eq_true] at read
    exact read.elim (expr_bound he) ih
  | receive _ _ _ ih =>
    simp [SharedReceive.reads] at read
    simpa [Surface.lookupType, Ne.symm read.1] using ih read.2
  | define _ he _ ih =>
    simp [SharedReceive.reads] at read
    rcases read with h | ⟨ne, h⟩
    · exact expr_bound he h
    · simpa [Surface.lookupType, Ne.symm ne] using ih h
  | branch he _ _ iy ino =>
    simp only [SharedReceive.reads, Bool.or_eq_true] at read
    rcases read with (h | h) | h
    · exact expr_bound he h
    · exact iy h
    · exact ino h

/-- With a fixed lexical type per name, Unit and false can share a bit.
    The names may be enumerated in any fixed order at a receive. -/
def key (names : List String) (env : Env) : List Bool :=
  names.map fun name => Surface.lookup name env == some (.bool true)

theorem key_exact {ctx p forbidden s out l r names}
    (typed : Surface.Typed forbidden ctx p s out)
    (left : Surface.EnvModels l ctx) (right : Surface.EnvModels r ctx)
    (live : ∀ n, n ∈ names ↔ SharedReceive.reads p n = true) :
    key names l = key names r ↔ SharedReceive.Agree l r (SharedReceive.reads p) := by
  rw [key, key, List.map_inj_left]
  constructor
  · intro same n read
    obtain ⟨ty, found⟩ := read_bound typed read
    obtain ⟨x, hx, tx⟩ := left n ty found
    obtain ⟨y, hy, ty'⟩ := right n ty found
    have bit := same n ((live n).mpr read)
    have eq := tx.trans ty'.symm
    rw [hx, hy] at bit ⊢
    cases x <;> cases y <;> try rfl
    · cases eq
    · cases eq
    · rename_i b c
      cases b <;> cases c <;> first | rfl | contradiction
  · intro agree n member
    rw [agree n ((live n).mp member)]

theorem key_specializes {ctx p forbidden s out l r names}
    (typed : Surface.Typed forbidden ctx p s out)
    (left : Surface.EnvModels l ctx) (right : Surface.EnvModels r ctx)
    (live : ∀ n, n ∈ names ↔ SharedReceive.reads p n = true)
    (same : key names l = key names r) :
    Surface.specialize p l = Surface.specialize p r :=
  SharedReceive.specialize_congr p ((key_exact typed left right live).mp same)

def project (p : Program) (env : Env) : Env :=
  env.filter fun entry => SharedReceive.reads p entry.1

/-- Force the projection before applying the suffix. Otherwise the kernel
    retains a different suspended filter for each earlier reply history. -/
private def select (p : Program) : Env → (Env → α) → α
  | [], f => f []
  | (name, v) :: rest, f =>
    if SharedReceive.reads p name then select p rest (fun env => f ((name, v) :: env))
    else select p rest f

private theorem select_eq (p : Program) (env : Env) (f : Env → α) :
    select p env f = f (project p env) := by
  induction env generalizing f with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨name, v⟩
    cases h : SharedReceive.reads p name <;> simp [select, project, h, ih]

theorem project_eq (p : Program) (env : Env) :
    Surface.specialize p (project p env) = Surface.specialize p env := by
  apply SharedReceive.specialize_congr
  intro name live
  induction env with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, v⟩
    by_cases same : name = key
    · subst key
      simp [project, live, Surface.lookup]
    · unfold project at *
      cases h : SharedReceive.reads p key <;> simp [h, Surface.lookup, same, ih]

private def factor (p : Program) (f : Env → Option Branch.Program) : Prepared :=
  match f [] with
  | some b => .closed b
  | none => .openEnv fun env => select p env f

private theorem factor_eq {p : Program} {f : Env → Option Branch.Program}
    (correct : ∀ env, f env = Surface.specialize p env) (env : Env) :
    (factor p f).apply env = Surface.specialize p env := by
  cases h : f [] with
  | none => simp [factor, h, Prepared.apply, select_eq, correct, project_eq]
  | some b =>
    have initial := Surface.specialize_sound ((correct []).symm.trans h)
    simpa [factor, h, Prepared.apply] using (Surface.specialize_complete (extend initial env)).symm

def prepare : Program → Prepared
  | .pure e => .openEnv fun env => (e.eval env).map .pure
  | .action a p => let k := prepare p; .openEnv fun env => (k.apply env).map (.seq a)
  | .send e p => let k := prepare p; .openEnv fun env =>
      (e.eval env).bind fun v => (k.apply env).map (.seq (.send v))
  | .define name e p => let k := prepare p; .openEnv fun env =>
      (e.eval env).bind fun v => k.apply ((name,v) :: env)
  | .branch e y n => let yes := prepare y; let no := prepare n; .openEnv fun env => do
      match ← e.eval env with
      | .bool true => yes.apply env
      | .bool false => no.apply env
      | .unit => none
  | .receive .unit name p => let k := prepare p; .openEnv fun env =>
      (k.apply ((name,.unit) :: env)).map (.seq (.recv .unit))
  | .receive .bool name p =>
    let k := prepare p
    let read := SharedReceive.reads p name
    factor (.receive .bool name p) fun env => do
      let y ← k.apply ((name,.bool true) :: env)
      if read then (k.apply ((name,.bool false) :: env)).map (.receive y)
      else return .receive y y

theorem prepare_eq (p : Program) (env : Env) : (prepare p).apply env = Surface.specialize p env := by
  induction p generalizing env with
  | pure => rfl
  | action a p ih => simp only [prepare, apply_open, Surface.specialize, ih]
  | send e p ih => simp only [prepare, apply_open, Surface.specialize, ih]
  | define name e p ih => simp only [prepare, apply_open, Surface.specialize, ih]
  | branch e y n iy ino =>
    cases he : e.eval env with
    | none => simp [prepare, apply_open, Surface.specialize, he]
    | some v => cases v with
      | unit => simp [prepare, apply_open, Surface.specialize, he]
      | bool bit => cases bit <;> simp [prepare, apply_open, Surface.specialize, he, iy, ino]
  | receive ty name p ih =>
    cases ty with
    | unit => simp only [prepare, apply_open, Surface.specialize, ih]
    | bool =>
      rw [prepare]
      apply factor_eq
      intro ρ
      cases used : SharedReceive.reads p name with
      | true => simp [ih, Surface.specialize]
      | false =>
        have same : Surface.specialize p ((name,.bool false) :: ρ) =
            Surface.specialize p ((name,.bool true) :: ρ) := by
          apply SharedReceive.specialize_congr
          intro key live
          have ne : key ≠ name := by rintro rfl; rw [used] at live; cases live
          simp [Surface.lookup, ne]
        simp only [ih, Surface.specialize, same]
        cases Surface.specialize p ((name,.bool true) :: ρ) <;> rfl

def closed (p : Program) : Branch.Program :=
  ((prepare (UnusedDefinitions.prune p)).apply []).getD (.pure .unit)

theorem specialized (admitted : Surface.check p forbidden s = some out) :
    Surface.specialize p [] = some (closed p) := by
  have typed := (Surface.check_iff.mp admitted).2
  obtain ⟨b,h⟩ := typed.specializable Surface.EnvModels.empty
  have orig := Surface.specialize_complete h
  have ready := (prepare_eq (UnusedDefinitions.prune p) []).trans
    ((UnusedDefinitions.specialize_eq typed Surface.EnvModels.empty).symm.trans orig)
  simpa [closed, ready] using orig

end Koto.ClosedContinuation
