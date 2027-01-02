import Proof.UsageFormation

/-! Type expressions use de Bruijn indices. The two children of a
    quantifier are the family and the body. Both bind Self. Rows are
    parameters, checked separately from the types that refer to them. -/
namespace Koto.SourceType
open RecursiveFunctions (under)

inductive ResourceKind where
  | fd | sock | ring | eventFd | timerFd | bufReg | ioVecReg | cqeBuf
  | token (k : ResourceKind)
  | sqe (k : ResourceKind)
  deriving DecidableEq

inductive Base where
  | unit | bool | int | bytes | addr | duration | hostError | stepIndex | report
  | reader | writer | seeker | op | policyAction | effect | bottom
  | resource (k : ResourceKind)
  | shadow (k : ResourceKind)
  | unbounded | ambient | focus
  deriving DecidableEq

inductive Unary where
  | outcome | resumed | eff | expr
  | req | reqExpr | world | preorder | transition | forcing | forcingExpr | rule | ruleExpr
  | dispatcher | backend
  deriving DecidableEq

inductive Binary where
  | prod | sum | arrow | cont | policyFrontier
  | effectful (row : Nat)
  | affine (row : Nat)
  | view | indexedView | checked | checkedExpr | guarded | guardedExpr | relation
  | suspension (indexed : Bool) (row : Nat)
  | frontier (indexed : Bool) (row : Nat)
  | operation | handler
  deriving DecidableEq

inductive Ty where
  | var (i : Nat)
  | base (b : Base)
  | one (op : Unary) (t : Ty)
  | two (op : Binary) (a b : Ty)
  | quant (family body : Ty)
  | mu (body : Ty)
  deriving DecidableEq

namespace Ty

def all := quant (.base .unbounded)
def arrow := two .arrow

def rename (r : Nat → Nat) : Ty → Ty
  | .var i => .var (r i)
  | .base b => .base b
  | .one op t => .one op (rename r t)
  | .two op a b => .two op (rename r a) (rename r b)
  | .quant f b => .quant (rename (under r) f) (rename (under r) b)
  | .mu b => .mu (rename (under r) b)

def up (σ : Nat → Ty) : Nat → Ty
  | 0 => .var 0
  | i+1 => (σ i).rename Nat.succ

def sub (σ : Nat → Ty) : Ty → Ty
  | .var i => σ i
  | .base b => .base b
  | .one op t => .one op (sub σ t)
  | .two op a b => .two op (sub σ a) (sub σ b)
  | .quant f b => .quant (sub (up σ) f) (sub (up σ) b)
  | .mu b => .mu (sub (up σ) b)

def head (a : Ty) : Nat → Ty
  | 0 => a
  | i+1 => .var i

def inst (b a : Ty) := b.sub (head a)

theorem rename_comp (t : Ty) (r s : Nat → Nat) :
    (t.rename r).rename s = t.rename (s ∘ r) := by
  have lift (r s : Nat → Nat) : under s ∘ under r = under (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing r s <;> simp_all only [rename,Function.comp_apply]

theorem sub_rename (t : Ty) (σ : Nat → Ty) (r : Nat → Nat) :
    (t.rename r).sub σ = t.sub (σ ∘ r) := by
  have lift (σ : Nat → Ty) (r : Nat → Nat) : up σ ∘ under r = up (σ ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing r σ <;> simp_all only [rename,sub,Function.comp_apply]

theorem rename_sub (t : Ty) (r : Nat → Nat) (σ : Nat → Ty) :
    (t.sub σ).rename r = t.sub (fun i => (σ i).rename r) := by
  have lift (σ : Nat → Ty) (r : Nat → Nat) :
      (fun i => (up σ i).rename (under r)) = up (fun i => (σ i).rename r) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [up,rename_comp]; rfl
  induction t generalizing r σ <;> simp_all only [rename,sub]

theorem sub_comp (t : Ty) (σ τ : Nat → Ty) :
    (t.sub σ).sub τ = t.sub (fun i => (σ i).sub τ) := by
  have lift (σ τ : Nat → Ty) :
      (fun i => (up σ i).sub (up τ)) = up (fun i => (σ i).sub τ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [up,sub_rename,rename_sub]; rfl
  induction t generalizing σ τ <;> simp_all only [sub]

theorem sub_id (t : Ty) : t.sub Ty.var = t := by
  have h : up Ty.var = Ty.var := by funext i; cases i <;> rfl
  induction t <;> simp_all only [sub]

theorem sub_inst (b a : Ty) (σ : Nat → Ty) :
    (b.inst a).sub σ = (b.sub (up σ)).inst (a.sub σ) := by
  simp only [inst,sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [head,up,sub_rename,Function.comp_def,sub_id,sub]

theorem inst_shift (b a : Ty) : (b.rename Nat.succ).inst a = b := by
  simp [inst,sub_rename,Function.comp_def,head,sub_id]

end Ty
end Koto.SourceType
