import Std

/-! Call-by-value recursive functions in the unrestricted polymorphic core.
    Term variables and type variables have separate de Bruijn indices. The
    operational terms erase type arguments and lambda annotations; the typing
    derivation retains each impredicative instantiation. -/
namespace Koto.RecursiveFunctions

def under (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => r i + 1

inductive Ty where
  | var (index : Nat)
  | unit
  | arr (arg result : Ty)
  | all (body : Ty)
  deriving DecidableEq, Repr

namespace Ty

def rename (r : Nat → Nat) : Ty → Ty
  | .var i => .var (r i)
  | .unit => .unit
  | .arr a b => .arr (rename r a) (rename r b)
  | .all a => .all (rename (under r) a)

def liftSub (s : Nat → Ty) : Nat → Ty
  | 0 => .var 0
  | i + 1 => (s i).rename Nat.succ

def sub (s : Nat → Ty) : Ty → Ty
  | .var i => s i
  | .unit => .unit
  | .arr a b => .arr (sub s a) (sub s b)
  | .all a => .all (sub (liftSub s) a)

def head (a : Ty) : Nat → Ty
  | 0 => a
  | i + 1 => .var i

def inst (body arg : Ty) := sub (head arg) body

theorem rename_comp (t : Ty) (r q : Nat → Nat) :
    (t.rename r).rename q = t.rename (q ∘ r) := by
  induction t generalizing r q with
  | var | unit => rfl
  | arr _ _ a b => simp [rename, a, b]
  | all _ ih =>
    simp only [rename, ih]
    congr 2
    funext i
    cases i <;> rfl

theorem sub_rename (t : Ty) (s : Nat → Ty) (r : Nat → Nat) :
    (t.rename r).sub s = t.sub (s ∘ r) := by
  induction t generalizing r s with
  | var | unit => rfl
  | arr _ _ a b => simp [rename, sub, a, b]
  | all _ ih =>
    simp only [rename, sub, ih]
    congr 2
    funext i
    cases i <;> rfl

theorem rename_sub (t : Ty) (s : Nat → Ty) (r : Nat → Nat) :
    (t.sub s).rename r = t.sub (fun i => (s i).rename r) := by
  induction t generalizing r s with
  | var | unit => rfl
  | arr _ _ a b => simp [rename, sub, a, b]
  | all _ ih =>
    simp only [rename, sub, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [liftSub, rename_comp, under, Function.comp_def]

theorem sub_comp (t : Ty) (s q : Nat → Ty) :
    (t.sub s).sub q = t.sub (fun i => (s i).sub q) := by
  induction t generalizing s q with
  | var | unit => rfl
  | arr _ _ a b => simp [sub, a, b]
  | all _ ih =>
    simp only [sub, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [liftSub, sub_rename, rename_sub, Function.comp_def]

theorem sub_id (t : Ty) : t.sub Ty.var = t := by
  induction t with
  | var | unit => rfl
  | arr _ _ a b => simp [sub, a, b]
  | all t ih =>
    have h : liftSub Ty.var = Ty.var := by funext i; cases i <;> rfl
    simp [sub, h, ih]

theorem sub_inst (body arg : Ty) (s : Nat → Ty) :
    (inst body arg).sub s = inst (body.sub (liftSub s)) (arg.sub s) := by
  simp only [inst, sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [head, liftSub, sub_rename, Function.comp_def, sub_id, sub]

theorem lift_shift (a : Ty) (s : Nat → Ty) :
    (a.rename Nat.succ).sub (liftSub s) = (a.sub s).rename Nat.succ := by
  simp [sub_rename, rename_sub, Function.comp_def, liftSub]

theorem inst_shift (a arg : Ty) : inst (a.rename Nat.succ) arg = a := by
  simp [inst, sub_rename, Function.comp_def, head, sub_id]

end Ty

inductive Term where
  | var (index : Nat)
  | unit
  | lam (body : Term)
  | recFun (body : Term)
  | app (fn arg : Term)
  | tabs (body : Term)
  | inst (fn : Term)
  deriving DecidableEq, Repr

inductive Value : Term → Prop where
  | var : Value (.var i)
  | unit : Value .unit
  | lam : Value (.lam body)
  | recFun : Value (.recFun body)
  | tabs : Value body → Value (.tabs body)

namespace Term

def rename (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .unit => .unit
  | .lam e => .lam (rename (under r) e)
  | .recFun e => .recFun (rename (under (under r)) e)
  | .app e a => .app (rename r e) (rename r a)
  | .tabs e => .tabs (rename r e)
  | .inst e => .inst (rename r e)

def liftSub (s : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i + 1 => (s i).rename Nat.succ

def sub (s : Nat → Term) : Term → Term
  | .var i => s i
  | .unit => .unit
  | .lam e => .lam (sub (liftSub s) e)
  | .recFun e => .recFun (sub (liftSub (liftSub s)) e)
  | .app e a => .app (sub s e) (sub s a)
  | .tabs e => .tabs (sub s e)
  | .inst e => .inst (sub s e)

def push (v : Term) (s : Nat → Term) : Nat → Term
  | 0 => v
  | i + 1 => s i

end Term

theorem Value.rename (h : Value e) (r : Nat → Nat) : Value (e.rename r) := by
  induction h <;> constructor <;> assumption

theorem Value.sub (h : Value e) (hs : ∀ i, Value (s i)) : Value (e.sub s) := by
  induction h with
  | var => apply hs
  | unit => exact .unit
  | lam => exact .lam
  | recFun => exact .recFun
  | tabs _ ih => exact .tabs ih

abbrev Context := List Ty
def shift (ctx : Context) := ctx.map (Ty.rename Nat.succ)

inductive Typed : Context → Term → Ty → Prop where
  | var : ctx[i]? = some a → Typed ctx (.var i) a
  | unit : Typed ctx .unit .unit
  | lam : Typed (a :: ctx) e b → Typed ctx (.lam e) (.arr a b)
  | recFun : Typed (a :: .arr a b :: ctx) e b → Typed ctx (.recFun e) (.arr a b)
  | app : Typed ctx f (.arr a b) → Typed ctx x a → Typed ctx (.app f x) b
  | tabs : Value e → Typed (shift ctx) e b → Typed ctx (.tabs e) (.all b)
  | inst : Typed ctx f (.all b) → (a : Ty) → Typed ctx (.inst f) (Ty.inst b a)

theorem Typed.types (h : Typed ctx e t) (s : Nat → Ty) :
    Typed (ctx.map (Ty.sub s)) e (t.sub s) := by
  induction h generalizing s with
  | var h => apply Typed.var; simp [List.getElem?_map, h]
  | unit => exact .unit
  | lam _ ih => exact .lam (ih s)
  | recFun _ ih => exact .recFun (ih s)
  | app _ _ f a => exact .app (f s) (a s)
  | tabs hv _ ih =>
    apply Typed.tabs hv
    simpa [shift, List.map_map, Function.comp_def, Ty.lift_shift] using ih (Ty.liftSub s)
  | inst _ a ih => rw [Ty.sub_inst]; exact .inst (ih s) (a.sub s)

private def Renames (ctx dst : Context) (r : Nat → Nat) : Prop :=
  ∀ {i a}, ctx[i]? = some a → dst[r i]? = some a

private theorem renames_under (h : Renames ctx dst r) :
    Renames (a :: ctx) (a :: dst) (under r) := by
  intro i b hi
  cases i with
  | zero => exact hi
  | succ i => exact h hi

private theorem renames_shift (h : Renames ctx dst r) :
    Renames (shift ctx) (shift dst) r := by
  intro i a hi
  simp only [shift, List.getElem?_map, Option.map_eq_some_iff] at hi ⊢
  obtain ⟨b, hb, rfl⟩ := hi
  exact ⟨b, h hb, rfl⟩

private theorem Typed.rename (h : Typed ctx e t) (hr : Renames ctx dst r) :
    Typed dst (e.rename r) t := by
  induction h generalizing dst r with
  | var h => exact .var (hr h)
  | unit => exact .unit
  | lam _ ih => exact .lam (ih (renames_under hr))
  | recFun _ ih => exact .recFun (ih (renames_under (renames_under hr)))
  | app _ _ f x => exact .app (f hr) (x hr)
  | tabs hv _ ih => exact .tabs (hv.rename r) (ih (renames_shift hr))
  | inst _ a ih => exact .inst (ih hr) a

private theorem Typed.shift (h : Typed ctx e t) :
    Typed (shift ctx) e (t.rename Nat.succ) := by
  have rename_eq (a : Ty) : a.rename Nat.succ = a.sub (Ty.var ∘ Nat.succ) := by
    rw [← Ty.sub_id (a.rename Nat.succ), Ty.sub_rename]
  have eq := funext rename_eq
  change Typed (ctx.map (Ty.rename Nat.succ)) e (t.rename Nat.succ)
  rw [eq]
  exact h.types _

private def Substitution (ctx dst : Context) (s : Nat → Term) : Prop :=
  ∀ {i a}, ctx[i]? = some a → Typed dst (s i) a

private theorem sub_under (hs : Substitution ctx dst s) :
    Substitution (a :: ctx) (a :: dst) (Term.liftSub s) := by
  intro i b hi
  cases i with
  | zero => exact .var hi
  | succ i => exact (hs hi).rename (fun {_ _} h => h)

private theorem values_under (hs : ∀ i, Value (s i)) : ∀ i, Value (Term.liftSub s i)
  | 0 => .var
  | i + 1 => (hs i).rename Nat.succ

private theorem sub_shift (hs : Substitution ctx dst s) :
    Substitution (shift ctx) (shift dst) s := by
  intro i b hi
  simp only [shift, List.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨a, ha, rfl⟩ := hi
  exact (hs ha).shift

theorem Typed.values (h : Typed ctx e t) (hv : ∀ i, Value (s i))
    (hs : ∀ {i a}, ctx[i]? = some a → Typed dst (s i) a) : Typed dst (e.sub s) t := by
  induction h generalizing dst s with
  | var h => exact hs h
  | unit => exact .unit
  | lam _ ih => exact .lam (ih (values_under hv) (sub_under hs))
  | recFun _ ih => exact .recFun (ih (values_under (values_under hv)) (sub_under (sub_under hs)))
  | app _ _ f x => exact .app (f hv hs) (x hv hs)
  | tabs v _ ih => exact .tabs (v.sub hv) (ih hv (sub_shift hs))
  | inst _ a ih => exact .inst (ih hv hs) a

private theorem sub_push (hs : Substitution ctx dst s) (hx : Typed dst v a) :
    Substitution (a :: ctx) dst (Term.push v s) := by
  intro i b hi
  cases i with
  | zero => simp at hi; cases hi; exact hx
  | succ i => exact hs hi

private theorem values_push (v : Value x) (hs : ∀ i, Value (s i)) :
    ∀ i, Value (Term.push x s i)
  | 0 => v
  | i + 1 => hs i

inductive Step : Term → Term → Prop where
  | beta : Value v → Step (.app (.lam e) v) (e.sub (Term.push v Term.var))
  | call : Value v → Step (.app (.recFun e) v)
      (e.sub (Term.push v (Term.push (.recFun e) Term.var)))
  | typeBeta : Value v → Step (.inst (.tabs v)) v
  | fn : Step f g → Step (.app f x) (.app g x)
  | arg : Value f → Step x y → Step (.app f x) (.app f y)
  | typeFn : Step f g → Step (.inst f) (.inst g)

theorem preservation (step : Step e e') (h : Typed ctx e t) : Typed ctx e' t := by
  induction step generalizing ctx t with
  | beta hv =>
    cases h with
    | app hf hx =>
      cases hf with
      | lam body => exact body.values (values_push hv (fun _ => .var))
                      (sub_push (fun {_ _} hi => .var hi) hx)
  | call hv =>
    cases h with
    | app hf hx =>
      cases hf with
      | recFun body =>
        exact body.values (values_push hv (values_push .recFun (fun _ => .var)))
          (sub_push (sub_push (fun {_ _} hi => .var hi) (.recFun body)) hx)
  | typeBeta _ =>
    cases h with
    | inst hf a =>
      cases hf with
      | tabs _ body =>
        have cancel : Ty.sub (Ty.head a) ∘ Ty.rename Nat.succ = id :=
          funext (fun t => Ty.inst_shift t a)
        simpa [shift, List.map_map, cancel, Ty.inst] using body.types (Ty.head a)
  | fn _ ih => cases h with | app hf hx => exact .app (ih hf) hx
  | arg _ _ ih => cases h with | app hf hx => exact .app hf (ih hx)
  | typeFn _ ih => cases h with | inst hf a => exact .inst (ih hf) a

private theorem arrow_value (hv : Value f) (h : Typed [] f (.arr a b)) :
    (∃ body, f = .lam body) ∨ ∃ body, f = .recFun body := by
  cases hv <;> cases h <;> simp_all

private theorem poly_value (hv : Value f) (h : Typed [] f (.all a)) :
    ∃ body, f = .tabs body ∧ Value body := by
  cases hv <;> cases h <;> simp_all

theorem progress (h : Typed [] e t) : Value e ∨ ∃ e', Step e e' := by
  generalize hctx : ([] : Context) = ctx at h
  induction h with
  | var hi => subst_vars; simp at hi
  | unit => exact .inl .unit
  | lam => exact .inl .lam
  | recFun => exact .inl .recFun
  | tabs hv => exact .inl (.tabs hv)
  | app hf _ ihf ihx =>
    subst_vars
    rcases ihf rfl with vf | ⟨g, step⟩
    · rcases ihx rfl with vx | ⟨y, step⟩
      · rcases arrow_value vf hf with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact .inr ⟨_, .beta vx⟩
        · exact .inr ⟨_, .call vx⟩
      · exact .inr ⟨_, .arg vf step⟩
    · exact .inr ⟨_, .fn step⟩
  | inst hf _ ih =>
    subst_vars
    rcases ih rfl with vf | ⟨g, step⟩
    · obtain ⟨_,rfl,v⟩ := poly_value vf hf
      exact .inr ⟨_, .typeBeta v⟩
    · exact .inr ⟨_, .typeFn step⟩

theorem Value.no_step (v : Value e) (s : Step e e') : False := by cases v <;> cases s

theorem deterministic (h : Step e x) (k : Step e y) : x = y := by
  induction h generalizing y <;> cases k <;>
    first | rfl | solve_by_elim [False.elim, Value.no_step, Value.lam, Value.recFun, Value.tabs]
          | congr 1 <;> solve_by_elim

def loop : Term := .recFun (.app (.var 1) (.var 0))

theorem loop_type (a b : Ty) : Typed [] loop (.arr a b) :=
  .recFun (.app (.var rfl) (.var rfl))

theorem loop_unfold (v : Value x) : Step (.app loop x) (.app loop x) := .call v

theorem polymorphic_identity : Typed [] (.tabs (.lam (.var 0))) (.all (.arr (.var 0) (.var 0))) :=
  .tabs .lam (.lam (.var rfl))

theorem instantiate_identity (a : Ty) :
    Typed [] (.inst (.tabs (.lam (.var 0)))) (.arr a a) := .inst polymorphic_identity a

end Koto.RecursiveFunctions
