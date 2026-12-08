import Std

/-! Principal judgments for closed constructors. Each hole is fresh at its
    position; repeated holes can be instantiated independently. -/
namespace Koto.Principal

inductive Ty where
  | unit | bool | prod (a b : Ty) | sum (a b : Ty)
  deriving DecidableEq, Repr

inductive Expr where
  | unit | lit (b : Bool) | pair (a b : Expr) | inl (a : Expr) | inr (b : Expr)
  deriving DecidableEq, Repr

inductive Typed : Expr → Ty → Prop where
  | unit : Typed .unit .unit
  | lit : Typed (.lit v) .bool
  | pair : Typed a x → Typed b y → Typed (.pair a b) (.prod x y)
  | inl : Typed a x → Typed (.inl a) (.sum x y)
  | inr : Typed b y → Typed (.inr b) (.sum x y)

inductive Scheme where
  | fresh | unit | bool | prod (a b : Scheme) | sum (a b : Scheme)
  deriving Repr

def Scheme.fits : Scheme → Ty → Bool
  | .fresh, _ | .unit, .unit | .bool, .bool => true
  | .prod a b, .prod x y | .sum a b, .sum x y => a.fits x && b.fits y
  | _, _ => false

def infer : Expr → Scheme
  | .unit => .unit
  | .lit _ => .bool
  | .pair a b => .prod (infer a) (infer b)
  | .inl a => .sum (infer a) .fresh
  | .inr b => .sum .fresh (infer b)

theorem complete {e t} (h : Typed e t) : (infer e).fits t = true := by
  induction h <;> simp_all [infer, Scheme.fits]

theorem sound {e t} (h : (infer e).fits t = true) : Typed e t := by
  induction e generalizing t <;> cases t <;> simp_all [infer, Scheme.fits]
  all_goals first | exact .unit | exact .lit | exact .pair (by solve_by_elim [And.left, And.right]) (by solve_by_elim [And.left, And.right]) | exact .inl (by solve_by_elim [And.left, And.right]) | exact .inr (by solve_by_elim [And.left, And.right])

theorem principal (e : Expr) (t : Ty) : (infer e).fits t = true ↔ Typed e t :=
  ⟨sound, complete⟩

theorem ambiguous : Typed (.inl .unit) (.sum .unit .unit) ∧
    Typed (.inl .unit) (.sum .unit .bool) := ⟨.inl .unit, .inl .unit⟩

end Koto.Principal
