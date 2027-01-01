import Proof.SurfaceRecovery

/-! Recheck a proposed source edit at the current instruction. The decision
    uses only the source checkpoint, its result and the reserved names. -/
namespace Koto.Surface

open Sequence (Value Result)
open EndpointBehavior (normal)

/-- A discarded receive has a single continuation. Normalize it once. -/
def editNormal : SharedReceive.Residual → Branch.Program
  | .pure v => .pure v
  | .seq a p => .seq a (editNormal p)
  | .receive y n => EndpointBehavior.choose (editNormal y) (editNormal n)
  | .shared p => .seq (.recv .bool) (editNormal p)

theorem editNormal_eq (r : SharedReceive.Residual) :
    editNormal r = normal (SharedReceive.expand r) := by
  induction r <;> simp_all [editNormal,SharedReceive.expand,normal,EndpointBehavior.choose]

def behavior (p : Program) (env : Env) :=
  (SharedReceive.specialize p env).map editNormal

theorem behavior_eq (p : Program) (env : Env) :
    behavior p env = (specialize p env).map normal := by
  rw [behavior,← SharedReceive.specialize_exact,Option.map_map]
  exact congrArg (fun f => (SharedReceive.specialize p env).map f) (funext editNormal_eq)

/-- Check every arm before comparing behavior at the current bindings. -/
def acceptsEdit (reserved : List String) (out : Result) (c : Config) (p : Program) : Bool :=
  decide (infer reserved p (scope c.env) c.state = some out) &&
  decide (behavior c.program c.env = behavior p c.env)

/-- Drop further unused names only after checking the edit in its input scope. -/
def edited (c : Config) (p : Program) : Config :=
  ⟨p,ClosedContinuation.project p c.env,c.state⟩

variable {reserved : List String} {out : Result} {c d : Config} {p : Program}

private theorem accepts_iff :
    acceptsEdit reserved out c p = true ↔
      Typed reserved (scope c.env) p c.state out ∧
      behavior c.program c.env = behavior p c.env := by
  simp only [acceptsEdit,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr ⟨infer_sound,infer_complete⟩ .rfl

private theorem at_cursor (cut : Cut slots out c l src) :
    ∃ b, behavior c.program c.env = some (normal b) ∧
      Installed.Ready slots src.code src.pc ⟨⟨b,c.state⟩,l⟩ out := by
  obtain ⟨_,b,sp,eq,ready⟩ := cut
  exact ⟨b,by simp [behavior_eq,specialize_complete sp,eq],ready⟩

private theorem projected (sp : Specializes p env b) :
    Specializes p (ClosedContinuation.project p env) b := by
  rw [← specialize_iff,ClosedContinuation.project_eq]
  exact specialize_complete sp

/-- A successful edit keeps the very same instruction, slots and owner.
    Conversely, every well-typed edit that can reuse this cut passes. -/
theorem Cut.edit_iff (cut : Cut slots out c l src) (ok : Checked reserved out c) :
    acceptsEdit reserved out c p = true ↔
      Typed reserved (scope c.env) p c.state out ∧
      Local reserved out (edited c p) ∧ Cut slots out (edited c p) l src := by
  obtain ⟨b,old,ready⟩ := at_cursor cut
  rw [accepts_iff,old]
  constructor
  · rintro ⟨typed,same⟩
    obtain ⟨q,sp⟩ := typed.specializable (scope_models _)
    have check : Checked reserved out ⟨p,c.env,c.state⟩ := ⟨ok.1,typed⟩
    simp only [behavior_eq,specialize_complete sp,Option.map_some,Option.some.injEq] at same
    exact ⟨typed,check.project,q,b,projected sp,same.symm,ready⟩
  · rintro ⟨typed,_,live⟩
    obtain ⟨q,next,ready'⟩ := at_cursor live
    have eq : b = q := EndpointReplacement.unique_residual ready.2.2 ready'.2.2
    simp only [edited,behavior_eq,ClosedContinuation.project_eq] at next
    rw [← behavior_eq] at next
    exact ⟨typed,eq.symm ▸ next.symm⟩

/-- Under the freely responding host model, rejection of a well-typed edit
    means that some future history can distinguish it. -/
theorem Checked.edit_iff (ok : Checked reserved out c)
    (fresh : EndpointBehavior.Fresh c.state l) (loans : Lifetime.Loans) :
    acceptsEdit reserved out c p = true ↔
      Typed reserved (scope c.env) p c.state out ∧
      ∀ es f s k, Observes loans c l es f s k ↔ Observes loans (edited c p) l es f s k := by
  rw [accepts_iff]
  refine and_congr_right fun typed => ?_
  obtain ⟨_,left⟩ := ok.2.specializable (scope_models _)
  obtain ⟨_,right⟩ := typed.specializable (scope_models _)
  simp only [behavior_eq,specialize_complete left,specialize_complete right,
    Option.map_some,Option.some.injEq]
  exact (equivalent_iff left (projected right) (ok.2.specializes (scope_models _) left)
    ok.1 fresh).symm

private theorem opposite {x : String} {u v : Env} (ctx : scope u = scope v)
    (ne : lookup x u ≠ lookup x v) :
    ∃ b, lookup x u = some (.bool b) ∧ lookup x v = some (.bool (!b)) := by
  have same := congrArg (lookupType x) ctx
  rw [lookup_scope,lookup_scope] at same
  cases a : lookup x u with
  | none => cases b : lookup x v <;> simp_all
  | some val =>
    rw [a,Option.map_some] at same
    obtain ⟨other,b,eq⟩ := Option.map_eq_some_iff.mp same.symm
    rw [a,b] at ne
    cases val <;> cases other <;> simp_all [Value.type]
    rename_i l r
    cases l <;> cases r <;> simp_all

/-- At the same cursor with the same static interface, suppose even one
    well-typed edit can change behavior. Two checkpoints then agree on
    every edit decision exactly when all their scalar values agree. -/
theorem Cut.same_edits_iff (left : Cut slots out c l src) (right : Cut slots out d k src)
    (ok : Checked reserved out d) (ctx : scope c.env = scope d.env)
    (state : c.state = d.state) (alt : Typed reserved (scope c.env) p c.state out)
    (changes : acceptsEdit reserved out c p = false) :
    (∀ q, acceptsEdit reserved out c q = acceptsEdit reserved out d q) ↔
      ∀ x, lookup x c.env = lookup x d.env := by
  constructor
  · intro agree x
    by_cases eq : lookup x c.env = lookup x d.env
    · exact eq
    obtain ⟨b,a,z⟩ := opposite ctx eq
    have test : (Expr.var x).infer (scope c.env) = some .bool := by
      simp [Expr.infer,lookup_scope,a,Value.type]
    -- Use the differing Boolean to choose the rejected edit here and the
    -- second checkpoint's own continuation there.
    let q := Program.branch (.var x) (if b then p else d.program) (if b then d.program else p)
    have orig : Typed reserved (scope c.env) d.program c.state out := by
      rw [ctx,state]; exact ok.2
    have typed : Typed reserved (scope c.env) q c.state out :=
      .branch test (by split <;> assumption) (by split <;> assumption)
    have here : behavior q c.env = behavior p c.env := by
      cases b <;> simp [q,behavior_eq,specialize,Expr.eval,a]
    have there : behavior q d.env = behavior d.program d.env := by
      cases b <;> simp [q,behavior_eq,specialize,Expr.eval,z]
    have accepts : acceptsEdit reserved out d q = true :=
      accepts_iff.mpr ⟨by rw [← ctx,← state]; exact typed,there.symm⟩
    have rejects : acceptsEdit reserved out c q = false := by
      simpa [acceptsEdit,infer_complete typed,infer_complete alt,here] using changes
    exact False.elim <| Bool.false_ne_true (rejects.symm.trans ((agree q).trans accepts))
  · intro values q
    obtain ⟨x,a,u⟩ := at_cursor left
    obtain ⟨y,b,v⟩ := at_cursor right
    have old : x = y := EndpointReplacement.unique_residual u.2.2 v.2.2
    have next : behavior q c.env = behavior q d.env := by
      rw [behavior_eq,behavior_eq]
      exact congrArg (Option.map normal) (SharedReceive.specialize_congr q fun x _ => values x)
    simp only [acceptsEdit,ctx,state,a,b,old,next]

end Koto.Surface
