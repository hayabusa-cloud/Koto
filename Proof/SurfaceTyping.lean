import Proof.Surface

/-! Static admission checks both source arms before specialization. -/

namespace Koto.Surface

open Sequence (Action Value Ty State Result)

abbrev Context := List (String × Ty)

def lookupType (name : String) : Context → Option Ty
  | [] => none
  | (key, ty) :: rest => if name = key then some ty else lookupType name rest

def Expr.infer : Expr → Context → Option Ty
  | .literal v, _ => some v.type
  | .var name, ctx => lookupType name ctx
  | .choose test yes no, ctx =>
      if test.infer ctx = some .bool ∧ yes.infer ctx = some .bool ∧ no.infer ctx = some .bool
      then some .bool else none

theorem Expr.infer_mono (le : ∀ x a, lookupType x ctx = some a → lookupType x later = some a)
    {e : Expr} (typed : e.infer ctx = some ty) : e.infer later = some ty := by
  induction e generalizing ty with
  | literal => exact typed
  | var name => exact le name _ typed
  | choose e y n ie iy ino =>
    simp only [Expr.infer] at typed ⊢
    split at typed
    next tests => simp [ie tests.1,iy tests.2.1,ino tests.2.2,← Option.some.inj typed]
    next => cases typed

def representative : Ty → Value
  | .unit => .unit
  | .bool => .bool false

@[simp] theorem representative_type (ty : Ty) : (representative ty).type = ty := by
  cases ty <;> rfl

def Fresh (forbidden : List String) (ctx : Context) (name : String) : Prop :=
  name ∉ forbidden ∧ lookupType name ctx = none

instance (forbidden : List String) (ctx : Context) (name : String) :
    Decidable (Fresh forbidden ctx name) := inferInstanceAs (Decidable (_ ∧ _))

inductive Typed (forbidden : List String) : Context → Program → State → Result → Prop where
  | pure : e.infer ctx = some ty → Typed forbidden ctx (.pure e) s ⟨ty, s⟩
  | action : a.Valid s mid → Typed forbidden ctx p mid out →
      Typed forbidden ctx (.action a p) s out
  | send : e.infer ctx = some ty → (Action.send (representative ty)).Valid s mid →
      Typed forbidden ctx p mid out → Typed forbidden ctx (.send e p) s out
  | receive : Fresh forbidden ctx name → (Action.recv ty).Valid s mid →
      Typed forbidden ((name, ty) :: ctx) p mid out →
      Typed forbidden ctx (.receive ty name p) s out
  | define : Fresh forbidden ctx name → e.infer ctx = some ty →
      Typed forbidden ((name, ty) :: ctx) p s out → Typed forbidden ctx (.define name e p) s out
  | branch : e.infer ctx = some .bool → Typed forbidden ctx yes s out →
      Typed forbidden ctx no s out → Typed forbidden ctx (.branch e yes no) s out

def infer (forbidden : List String) : Program → Context → State → Option Result
  | .pure e, ctx, s => (e.infer ctx).map fun ty => ⟨ty, s⟩
  | .action a p, ctx, s => (a.advance s).bind (infer forbidden p ctx)
  | .send e p, ctx, s => (e.infer ctx).bind fun ty =>
      ((Action.send (representative ty)).advance s).bind (infer forbidden p ctx)
  | .receive ty name p, ctx, s =>
      if Fresh forbidden ctx name then
        ((Action.recv ty).advance s).bind (infer forbidden p ((name, ty) :: ctx))
      else none
  | .define name e p, ctx, s =>
      if Fresh forbidden ctx name then
        (e.infer ctx).bind fun ty => infer forbidden p ((name, ty) :: ctx) s
      else none
  | .branch e yes no, ctx, s => (e.infer ctx).bind fun ty =>
      if ty = .bool then
        (infer forbidden yes ctx s).bind fun left =>
          (infer forbidden no ctx s).bind fun right =>
            if left = right then some left else none
      else none

def check (p : Program) (forbidden : List String) (s : State) : Option Result :=
  if s.owned.Nodup then infer forbidden p [] s else none

theorem infer_sound {forbidden : List String} {p : Program} {ctx : Context}
    {s : State} {out : Result} (h : infer forbidden p ctx s = some out) :
    Typed forbidden ctx p s out := by
  induction p generalizing ctx s with
  | pure e =>
    obtain ⟨ty, expr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .pure expr
  | action a p ih =>
    obtain ⟨mid, action, tail⟩ := Option.bind_eq_some_iff.mp h
    exact .action (Sequence.Action.advance_iff.mp action) (ih tail)
  | define name e p ih =>
    simp only [infer] at h
    split at h
    next fresh =>
      obtain ⟨ty, expr, tail⟩ := Option.bind_eq_some_iff.mp h
      exact .define fresh expr (ih tail)
    next => contradiction
  | send e p ih =>
    obtain ⟨ty, expr, mid, action, tail⟩ :=
      (by simpa only [infer, Option.bind_eq_some_iff] using h)
    exact .send expr (Sequence.Action.advance_iff.mp action) (ih tail)
  | receive ty name p ih =>
    simp only [infer] at h
    split at h
    next fresh =>
      obtain ⟨mid, action, tail⟩ := Option.bind_eq_some_iff.mp h
      exact .receive fresh (Sequence.Action.advance_iff.mp action) (ih tail)
    next => contradiction
  | branch e yes no iy ino =>
    obtain ⟨ty, expr, rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest
    next same =>
      subst ty
      obtain ⟨left, hl, right, hr, accepted⟩ :=
        (by simpa only [Option.bind_eq_some_iff] using rest)
      split at accepted
      next same =>
        cases Option.some.inj accepted
        subst right
        exact .branch expr (iy hl) (ino hr)
      next => contradiction
    next => contradiction

theorem infer_complete {forbidden : List String} {p : Program} {ctx : Context}
    {s : State} {out : Result} (h : Typed forbidden ctx p s out) :
    infer forbidden p ctx s = some out := by
  induction h with
  | pure expr => simp [infer, expr]
  | action action _ ih => simp [infer, Sequence.Action.advance_iff.mpr action, ih]
  | send expr action _ ih => simp [infer, expr, Sequence.Action.advance_iff.mpr action, ih]
  | receive fresh action _ ih => simp [infer, fresh, Sequence.Action.advance_iff.mpr action, ih]
  | define fresh expr _ ih => simp [infer, fresh, expr, ih]
  | branch expr _ _ iy ino => simp [infer, expr, iy, ino]

theorem check_iff {p : Program} {forbidden : List String} {s : State} {out : Result} :
    check p forbidden s = some out ↔ s.WF ∧ Typed forbidden [] p s out := by
  unfold check
  split
  next wf => exact ⟨fun h => ⟨wf, infer_sound h⟩, fun h => infer_complete h.2⟩
  next no =>
    constructor
    · intro h; contradiction
    · intro h; exact False.elim (no h.1)

def EnvModels (env : Env) (ctx : Context) : Prop :=
  ∀ name ty, lookupType name ctx = some ty →
    ∃ v, lookup name env = some v ∧ v.type = ty

theorem EnvModels.empty : EnvModels [] [] := by
  intro name ty h
  cases h

theorem EnvModels.extend {env : Env} {ctx : Context} (h : EnvModels env ctx)
    (name : String) (v : Value) : EnvModels ((name, v) :: env) ((name, v.type) :: ctx) := by
  intro key ty found
  simp only [lookupType] at found
  by_cases same : key = name
  · subst key
    simp only [↓reduceIte, Option.some.injEq] at found
    exact ⟨v, by simp [lookup], found⟩
  · simp only [same, ↓reduceIte] at found
    obtain ⟨value, eval, typed⟩ := h key ty found
    exact ⟨value, by simp [lookup, same, eval], typed⟩

theorem Expr.eval_typed {e : Expr} {ctx : Context} {env : Env} {ty : Ty}
    (h : e.infer ctx = some ty) (models : EnvModels env ctx) :
    ∃ v, e.eval env = some v ∧ v.type = ty := by
  induction e generalizing ty with
  | literal v => exact ⟨v, rfl, Option.some.inj h⟩
  | var name => exact models name ty h
  | choose test yes no it iy ino =>
    simp only [Expr.infer] at h
    split at h
    next typed =>
      cases h
      obtain ⟨v, eval, kind⟩ := it typed.1
      cases v with
      | unit => cases kind
      | bool b =>
        cases b with
        | false => simpa [Expr.eval, eval] using ino typed.2.2
        | true => simpa [Expr.eval, eval] using iy typed.2.1
    next => contradiction

theorem send_valid {ty : Ty} {v : Value} {s mid : State}
    (valid : (Action.send (representative ty)).Valid s mid) (typed : v.type = ty) :
    (Action.send v).Valid s mid := by
  cases valid
  simpa only [representative_type, typed] using (Action.Valid.send (v := v))

/-- Static admission suffices to construct a finite specialization. -/
theorem Typed.specializable {forbidden : List String} {ctx : Context} {p : Program}
    {s : State} {out : Result} (typed : Typed forbidden ctx p s out)
    {env : Env} (models : EnvModels env ctx) : ∃ b, Specializes p env b := by
  induction typed generalizing env with
  | pure expr =>
    obtain ⟨v, eval, _⟩ := Expr.eval_typed expr models
    exact ⟨_, .pure eval⟩
  | action valid tail ih =>
    obtain ⟨b, related⟩ := ih models
    exact ⟨_, .action related⟩
  | send expr valid tail ih =>
    obtain ⟨v, eval, _⟩ := Expr.eval_typed expr models
    obtain ⟨b, related⟩ := ih models
    exact ⟨_, .send eval related⟩
  | define fresh expr tail ih =>
    obtain ⟨v, eval, ty⟩ := Expr.eval_typed expr models
    obtain ⟨b, related⟩ := ih (ty ▸ models.extend _ v)
    exact ⟨b, .define eval related⟩
  | @receive ctx name ty s mid p out fresh valid tail ih =>
    cases ty with
    | unit =>
      obtain ⟨b, related⟩ := ih (models.extend name .unit)
      exact ⟨_, .unit related⟩
    | bool =>
      obtain ⟨yes, left⟩ := ih (models.extend name (.bool true))
      obtain ⟨no, right⟩ := ih (models.extend name (.bool false))
      exact ⟨_, .bool left right⟩
  | branch expr left right iy ino =>
    obtain ⟨v, eval, ty⟩ := Expr.eval_typed expr models
    cases v with
    | unit => cases ty
    | bool value =>
      cases value with
      | false =>
        obtain ⟨b, related⟩ := ino models
        exact ⟨_, .branch eval related⟩
      | true =>
        obtain ⟨b, related⟩ := iy models
        exact ⟨_, .branch eval related⟩

theorem Typed.specializes {forbidden : List String} {ctx : Context} {p : Program}
    {s : State} {out : Result} (typed : Typed forbidden ctx p s out)
    {env : Env} {b : Branch.Program} (models : EnvModels env ctx)
    (related : Specializes p env b) : Branch.Typed b s out := by
  induction typed generalizing env b with
  | pure expr =>
    cases related with
    | pure eval =>
      obtain ⟨v, found, ty⟩ := Expr.eval_typed expr models
      cases Option.some.inj (eval.symm.trans found)
      exact ty ▸ Branch.Typed.pure
  | action valid tail ih =>
    cases related with
    | action rest => exact .seq valid (ih models rest)
  | define fresh expr tail ih =>
    cases related with
    | define eval rest =>
      obtain ⟨v, found, ty⟩ := Expr.eval_typed expr models
      cases Option.some.inj (eval.symm.trans found)
      exact ih (ty ▸ models.extend _ _) rest
  | send expr valid tail ih =>
    cases related with
    | send eval rest =>
      obtain ⟨v, found, ty⟩ := Expr.eval_typed expr models
      cases Option.some.inj (eval.symm.trans found)
      exact .seq (send_valid valid ty) (ih models rest)
  | receive fresh valid tail ih =>
    cases related with
    | unit rest => exact .seq valid (ih (models.extend _ .unit) rest)
    | bool left right =>
      exact .receive valid (ih (models.extend _ (.bool true)) left)
        (ih (models.extend _ (.bool false)) right)
  | branch expr left right iy ino =>
    cases related with
    | @branch value _ _ _ _ _ eval rest =>
      cases value with
      | false => exact ino models rest
      | true => exact iy models rest

theorem checked_specializes {p : Program} {forbidden : List String} {s : State}
    {out : Result} {b : Branch.Program} (accepted : check p forbidden s = some out)
    (specialized : specialize p [] = some b) : Branch.check b s = some out := by
  obtain ⟨wf, typed⟩ := check_iff.mp accepted
  exact Branch.check_iff.mpr ⟨wf, typed.specializes EnvModels.empty (specialize_sound specialized)⟩

namespace TypingExamples

/-- Short-circuiting can hide an undefined name from evaluation. Admission
    must still check an unused definition before accepting the endpoint. -/
theorem unused_operand_rejected :
    let source := Program.define "unused"
      (.choose (.literal (.bool false)) (.var "missing") (.literal (.bool false)))
      (.pure (.literal .unit))
    check source [] ⟨[], none⟩ = none ∧ specialize source [] = some (.pure .unit) := by decide

theorem dead_arm_rejected :
    check (.branch (.literal (.bool true)) (.pure (.literal .unit))
      (.pure (.var "missing"))) [] ⟨[], none⟩ = none := by decide

theorem unequal_residual_rejected :
    check (.branch (.literal (.bool false)) (.action .close (.pure (.literal .unit)))
      (.pure (.literal .unit))) [] ⟨[], some .end⟩ = none := by decide

theorem shadow_rejected :
    check (.receive .bool "x" (.receive .bool "x" (.pure (.var "x")))) []
      ⟨[], some (.recv .bool (.recv .bool .end))⟩ = none := by decide

theorem resource_name_rejected :
    check (.receive .bool "buffer" (.pure (.var "buffer"))) ["buffer"]
      ⟨[], some (.recv .bool .end)⟩ = none := by decide

theorem echo_accepted : check Examples.echo []
    ⟨[], some (.recv .bool (.send .bool .end))⟩ = some ⟨.bool, ⟨[], some .end⟩⟩ := by decide

end TypingExamples
end Koto.Surface
