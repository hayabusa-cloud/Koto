import Proof.RecursiveRelation
import Proof.RecursiveFunctions

/-! Positive type arguments may themselves bind recursive types. Each
    constructor supplies its own action on relations and its closure laws.
    Parameters held fixed by the constructor need no variance assumption. -/
namespace Koto.RecursiveRelation

variable {Q : Type} {D : Discipline Q}

abbrev Env (Q : Type) := Nat → Q → Prop

structure Layer (D : Discipline Q) where
  Index : Type
  apply : (Index → Q → Prop) → Q → Prop
  mono : ∀ A B : Index → Q → Prop, (∀ i q, A i q → B i q) →
    ∀ q, apply A q → apply B q
  closed : ∀ A, (∀ i, Admits D (A i)) → Admits D (apply A)

inductive Shape (D : Discipline Q) where
  | var : Nat → Shape D
  | form (op : Layer D) (args : op.Index → Shape D)
  | mu : Shape D → Shape D

def push {A : Type u} (v : A) (ρ : Nat → A) : Nat → A
  | 0 => v
  | n+1 => ρ n

namespace Shape

def denote : Shape D → Env Q → Q → Prop
  | .var i, ρ => ρ i
  | .form op ts, ρ => op.apply fun i => (ts i).denote ρ
  | .mu t, ρ => greatest D fun R => t.denote (push R ρ)

def Supports (D : Discipline Q) (ρ : Env Q) := ∀ i, Admits D (ρ i)

variable {ρ σ : Env Q}

theorem monotone (t : Shape D) (le : ∀ i q, ρ i q → σ i q) :
    ∀ q, t.denote ρ q → t.denote σ q := by
  induction t generalizing ρ σ with
  | var i => exact le i
  | form op ts ih => exact op.mono _ _ fun i => ih i le
  | mu t ih =>
    apply greatest_mono
    intro R
    apply ih
    intro i
    cases i with
    | zero => exact fun _ h => h
    | succ i => exact le i

theorem closed (t : Shape D) (ok : Supports D ρ) : Admits D (t.denote ρ) := by
  induction t with
  | var i => exact ok i
  | form op ts ih => exact op.closed _ ih
  | mu t => exact admissible D _

theorem equation (t : Shape D) (ok : Supports D ρ) :
    (mu t).denote ρ = t.denote (push ((mu t).denote ρ) ρ) := by
  have pos : Positive (fun R => t.denote (push R ρ)) := by
    intro R S le
    apply monotone
    intro i
    cases i with
    | zero => exact le
    | succ i => exact fun _ h => h
  have valid : ∀ R, Admits D R → Admits D (t.denote (push R ρ)) := by
    intro R good
    apply closed
    intro i
    cases i with
    | zero => exact good
    | succ i => exact ok i
  funext q
  exact propext (exact_unfold pos valid q)

open RecursiveFunctions (under)

def rename (r : Nat → Nat) : Shape D → Shape D
  | .var i => .var (r i)
  | .form op ts => .form op (fun i => (ts i).rename r)
  | .mu t => .mu (t.rename (under r))

def lift (s : Nat → Shape D) : Nat → Shape D
  | 0 => .var 0
  | n+1 => (s n).rename Nat.succ

def sub (s : Nat → Shape D) : Shape D → Shape D
  | .var i => s i
  | .form op ts => .form op (fun i => (ts i).sub s)
  | .mu t => .mu (t.sub (lift s))

theorem rename_denote (t : Shape D) (r : Nat → Nat) (ρ : Env Q) :
    (t.rename r).denote ρ = t.denote (ρ ∘ r) := by
  induction t generalizing r ρ with
  | var => rfl
  | form op ts ih => exact congrArg op.apply (funext fun i => ih i r ρ)
  | mu t ih =>
    apply congrArg (greatest D)
    funext R
    rw [ih]
    apply congrArg t.denote
    funext i
    cases i <;> rfl

theorem substitution (t : Shape D) (s : Nat → Shape D) (ρ : Env Q) :
    (t.sub s).denote ρ = t.denote (fun i => (s i).denote ρ) := by
  induction t generalizing s ρ with
  | var => rfl
  | form op ts ih => exact congrArg op.apply (funext fun i => ih i s ρ)
  | mu t ih =>
    apply congrArg (greatest D)
    funext R
    rw [ih]
    apply congrArg t.denote
    funext i
    cases i with
    | zero => rfl
    | succ i => exact rename_denote (s i) Nat.succ (push R ρ)

def unroll (t : Shape D) := t.sub (push (mu t) var)

theorem unfold_same_index (t : Shape D) (ok : Supports D ρ) :
    (mu t).denote ρ = t.unroll.denote ρ := by
  rw [unroll,substitution,equation t ok]
  apply congrArg t.denote
  funext i
  cases i <;> rfl

inductive Converts : Shape D → Shape D → Prop where
  | refl : Converts t t
  | symm : Converts a b → Converts b a
  | trans : Converts a b → Converts b c → Converts a c
  | unfold (t) : Converts (.mu t) t.unroll
  | form {op : Layer D} {a b : op.Index → Shape D} :
      (∀ i, Converts (a i) (b i)) → Converts (.form op a) (.form op b)
  | mu : Converts a b → Converts (.mu a) (.mu b)

/-- Congruence under a binder only needs agreement at admissible inputs.
    Each candidate used by coinduction supplies that evidence. -/
theorem conversion {a b : Shape D} (d : Converts a b) (ok : Supports D ρ) :
    a.denote ρ = b.denote ρ := by
  induction d generalizing ρ with
  | refl => rfl
  | symm _ ih => exact (ih ok).symm
  | trans _ _ ih jh => exact (ih ok).trans (jh ok)
  | unfold t => exact unfold_same_index t ok
  | @form op a b _ ih => exact congrArg op.apply (funext fun i => ih i ok)
  | @mu a b _ ih =>
    have same (R : Q → Prop) (good : Admits D R) :
        a.denote (push R ρ) = b.denote (push R ρ) := by
      apply ih
      intro i
      cases i with
      | zero => exact good
      | succ i => exact ok i
    funext q
    apply propext
    constructor
    · rintro ⟨R,good,post,h⟩
      exact ⟨R,good,fun i x => (congrFun (same R good) i).mp (post i x),h⟩
    · rintro ⟨R,good,post,h⟩
      exact ⟨R,good,fun i x => (congrFun (same R good) i).mpr (post i x),h⟩

end Shape
end Koto.RecursiveRelation
