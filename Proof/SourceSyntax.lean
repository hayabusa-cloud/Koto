import Proof.SourceBound
import Proof.UsageEnvironment

/-! Pure source syntax and reduction before type erasure. A value moved
    under a type binder must be shifted in its annotations, even when
    no term variables are introduced. -/
namespace Koto.SourceType
open RecursiveFunctions (Term under)

inductive Expr where
  | var (index : Nat)
  | unit
  | lam (arg : Ty) (body : Expr)
  | recFun (arg : Ty) (body : Expr)
  | app (fn arg : Expr)
  | tabs (family : Ty) (body : Expr)
  | inst (fn : Expr) (arg : Ty)

namespace Expr

def raw : Expr → Term
  | .var i => .var i
  | .unit => .unit
  | .lam _ b => .lam b.raw
  | .recFun _ b => .recFun b.raw
  | .app f x => .app f.raw x.raw
  | .tabs _ b => .tabs b.raw
  | .inst f _ => .inst f.raw

def types (σ : Nat → Ty) : Expr → Expr
  | .var i => .var i
  | .unit => .unit
  | .lam a b => .lam (a.sub σ) (b.types σ)
  | .recFun a b => .recFun (a.sub σ) (b.types σ)
  | .app f x => .app (f.types σ) (x.types σ)
  | .tabs g b => .tabs (g.sub (Ty.up σ)) (b.types (Ty.up σ))
  | .inst f a => .inst (f.types σ) (a.sub σ)

def rename (r : Nat → Nat) : Expr → Expr
  | .var i => .var (r i)
  | .unit => .unit
  | .lam a b => .lam a (b.rename (under r))
  | .recFun a b => .recFun a (b.rename (under (under r)))
  | .app f x => .app (f.rename r) (x.rename r)
  | .tabs g b => .tabs g (b.rename r)
  | .inst f a => .inst (f.rename r) a

def liftSub (s : Nat → Expr) : Nat → Expr
  | 0 => .var 0
  | i+1 => (s i).rename Nat.succ

def raise (s : Nat → Expr) (i : Nat) := (s i).types (Ty.var ∘ Nat.succ)

def sub (s : Nat → Expr) : Expr → Expr
  | .var i => s i
  | .unit => .unit
  | .lam a b => .lam a (b.sub (liftSub s))
  | .recFun a b => .recFun a (b.sub (liftSub (liftSub s)))
  | .app f x => .app (f.sub s) (x.sub s)
  | .tabs g b => .tabs g (b.sub (raise s))
  | .inst f a => .inst (f.sub s) a

def push (v : Expr) (s : Nat → Expr) : Nat → Expr
  | 0 => v
  | i+1 => s i

theorem raw_types (e : Expr) (σ : Nat → Ty) : (e.types σ).raw = e.raw := by
  induction e generalizing σ <;> simp_all only [types,raw]

theorem raw_rename (e : Expr) (r : Nat → Nat) : (e.rename r).raw = e.raw.rename r := by
  induction e generalizing r <;> simp_all only [rename,raw,Term.rename]

theorem raw_lift (s : Nat → Expr) : raw ∘ liftSub s = Term.liftSub (raw ∘ s) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact raw_rename _ _

theorem raw_raise (s : Nat → Expr) : raw ∘ raise s = raw ∘ s :=
  funext fun _ => raw_types _ _

theorem raw_push (e : Expr) (s : Nat → Expr) : raw ∘ push e s = Term.push e.raw (raw ∘ s) := by
  funext i; cases i <;> rfl

theorem raw_sub (e : Expr) (s : Nat → Expr) : (e.sub s).raw = e.raw.sub (raw ∘ s) := by
  induction e generalizing s <;> simp_all only [sub,raw,Term.sub,raw_lift,raw_raise]
  rfl

end Expr

abbrev Val (e : Expr) := RecursiveFunctions.Value e.raw

inductive Reduces : Expr → Expr → Prop where
  | beta : Val v → Reduces (.app (.lam a b) v) (b.sub (Expr.push v Expr.var))
  | call : Val v → Reduces (.app (.recFun a b) v)
      (b.sub (Expr.push v (Expr.push (.recFun a b) Expr.var)))
  | typeBeta : Val v → Reduces (.inst (.tabs f v) a) (v.types (Ty.head a))
  | fn : Reduces f g → Reduces (.app f x) (.app g x)
  | arg : Val f → Reduces x y → Reduces (.app f x) (.app f y)
  | typeFn : Reduces f g → Reduces (.inst f a) (.inst g a)

theorem Reduces.lower (h : Reduces e z) : RecursiveFunctions.Step e.raw z.raw := by
  induction h with
  | beta v => rw [Expr.raw_sub,Expr.raw_push]; exact .beta v
  | call v => rw [Expr.raw_sub,Expr.raw_push,Expr.raw_push]; exact .call v
  | typeBeta v => rw [Expr.raw_types]; exact .typeBeta v
  | fn _ ih => exact .fn ih
  | arg v _ ih => exact .arg v ih
  | typeFn _ ih => exact .typeFn ih

theorem Expr.reflect (e : Expr) (h : RecursiveFunctions.Step e.raw t) :
    ∃ z, Reduces e z ∧ z.raw = t := by
  induction e generalizing t with
  | app f x l r =>
    rw [raw] at h
    generalize eq : f.raw = p at h
    cases h with
    | fn h =>
      obtain ⟨_,s,rfl⟩ := l (eq.symm ▸ h)
      exact ⟨_,.fn s,rfl⟩
    | arg v h =>
      obtain ⟨_,s,rfl⟩ := r h
      subst p; exact ⟨_,.arg v s,rfl⟩
    | beta v =>
      cases f <;> cases eq
      exact ⟨_,.beta v,by rw [raw_sub,raw_push]; rfl⟩
    | call v =>
      cases f <;> cases eq
      exact ⟨_,.call v,by rw [raw_sub,raw_push,raw_push]; rfl⟩
  | inst f a ih =>
    rw [raw] at h
    generalize eq : f.raw = p at h
    cases h with
    | typeFn s =>
      subst p
      obtain ⟨_,q,rfl⟩ := ih s
      exact ⟨_,.typeFn q,rfl⟩
    | typeBeta v =>
      cases f <;> cases eq
      exact ⟨_,.typeBeta v,raw_types ..⟩
  | _ => cases h

end Koto.SourceType
