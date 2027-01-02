import Proof.SourceType

/-! A strictly positive occurrence passes through a suspension before
    returning to its binder. No domain or constraint parameter can
    regain positivity by passing through a second suspension. -/
namespace Koto.SourceType
open RecursiveFunctions (under)
open RecursiveFunctions.Usage (extend)

inductive Path where
  | outside | guarded | forbidden
  deriving DecidableEq

def Path.delay : Path → Path
  | .forbidden => .forbidden
  | _ => .guarded

/-- Predicates on an ambient input and the ambient argument supplied to
    a resumption are kept fixed. Only the answer varies in a suspension. -/
def Unary.path (p : Path) : Unary → Path
  | .outcome | .resumed | .eff | .expr => p
  | _ => .forbidden

def Binary.left (p : Path) : Binary → Path
  | .prod | .sum | .policyFrontier | .view | .indexedView | .checked | .checkedExpr
  | .guarded | .guardedExpr => p
  | _ => .forbidden

def Binary.right (p : Path) : Binary → Path
  | .operation | .handler | .relation => .forbidden
  | .suspension .. => p.delay
  | _ => p

abbrev Test := Nat → Path → Bool

def localName : Path → Bool := fun _ => true

def Ty.walk (e : Test) (p : Path) : Ty → Bool
  | .var i => e i p
  | .base _ => true
  | .one op b => b.walk e (op.path p)
  | .two op a b => a.walk e (op.left p) && b.walk e (op.right p)
  | .quant f b => f.walk (extend localName e) .forbidden && b.walk (extend localName e) p
  | .mu b => b.walk (extend localName e) p

def allowed : Test
  | 0, p => decide (p = .guarded)
  | _+1, _ => true

def Ty.guarded (t : Ty) := t.walk allowed .outside

/-- Occurrences are paths to the original variable, including under
    any number of intervening binders. -/
inductive Occurs : Ty → Path → Nat → Path → Prop where
  | var : Occurs (.var i) p i p
  | one : Occurs b (op.path p) i q → Occurs (.one op b) p i q
  | left : Occurs a (op.left p) i q → Occurs (.two op a b) p i q
  | right : Occurs b (op.right p) i q → Occurs (.two op a b) p i q
  | family : Occurs f .forbidden (i+1) q → Occurs (.quant f b) p i q
  | body : Occurs b p (i+1) q → Occurs (.quant f b) p i q
  | mu : Occurs b p (i+1) q → Occurs (.mu b) p i q

theorem Occurs.test (h : Occurs t p i q) (yes : t.walk e p = true) : e i q = true := by
  induction h generalizing e with
  | var => exact yes
  | one _ ih => exact ih yes
  | left _ ih | family _ ih => exact ih (Bool.and_eq_true _ _ ▸ yes : _ ∧ _).1
  | right _ ih | body _ ih => exact ih (Bool.and_eq_true _ _ ▸ yes : _ ∧ _).2
  | mu _ ih => exact ih yes

theorem walk_iff (t : Ty) (e : Test) (p : Path) :
    t.walk e p = true ↔ ∀ i q, Occurs t p i q → e i q = true := by
  refine ⟨fun yes _ _ occurs => occurs.test yes,?_⟩
  intro all
  induction t generalizing e p with
  | var => exact all _ _ .var
  | base => rfl
  | one op _ ih => exact ih e (op.path p) fun _ _ h => all _ _ (.one h)
  | two op _ _ l r =>
    rw [Ty.walk,Bool.and_eq_true]
    exact ⟨l e (op.left p) fun _ _ h => all _ _ (.left h),
       r e (op.right p) fun _ _ h => all _ _ (.right h)⟩
  | quant _ _ l r =>
    rw [Ty.walk,Bool.and_eq_true]
    constructor
    · apply l (extend localName e) .forbidden
      rintro (_|i) q h
      · rfl
      · exact all _ _ (.family h)
    · apply r (extend localName e) p
      rintro (_|i) q h
      · rfl
      · exact all _ _ (.body h)
  | mu _ ih =>
    apply ih (extend localName e) p
    rintro (_|i) q h
    · rfl
    · exact all _ _ (.mu h)

theorem guarded_iff (b : Ty) :
    b.guarded = true ↔ ∀ q, Occurs b .outside 0 q → q = .guarded := by
  rw [Ty.guarded,walk_iff]
  constructor
  · exact fun yes q h => of_decide_eq_true (yes 0 q h)
  · rintro all (_|i) q h
    · exact decide_eq_true (all q h)
    · rfl

theorem walk_rename (t : Ty) (r : Nat → Nat) (e : Test) (p : Path) :
    (t.rename r).walk e p = t.walk (e ∘ r) p := by
  have lift (e : Test) (r : Nat → Nat) :
      extend localName e ∘ under r = extend localName (e ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing r e p <;> simp_all only [Ty.walk,Ty.rename,Function.comp_apply]

theorem walk_sub (t : Ty) (σ : Nat → Ty) (e : Test) (p : Path) :
    (t.sub σ).walk e p = t.walk (fun i q => (σ i).walk e q) p := by
  have lift (e : Test) (σ : Nat → Ty) :
      (fun i q => (Ty.up σ i).walk (extend localName e) q) =
      extend localName (fun i q => (σ i).walk e q) := by
    funext i q
    cases i with
    | zero => rfl
    | succ i => exact walk_rename (σ i) Nat.succ (extend localName e) q
  induction t generalizing σ e p <;> simp_all only [Ty.walk,Ty.sub]

theorem guard_rename (b : Ty) (r : Nat → Nat) :
    (b.rename (under r)).guarded = b.guarded := by
  have eq : allowed ∘ under r = allowed := by funext i; cases i <;> rfl
  rw [Ty.guarded,walk_rename,eq]; rfl

theorem guard_sub (b : Ty) (σ : Nat → Ty) :
    (b.sub (Ty.up σ)).guarded = b.guarded := by
  have eq : (fun i q => (Ty.up σ i).walk allowed q) = allowed := by
    funext i q
    cases i with
    | zero => rfl
    | succ i =>
      rw [Ty.up,walk_rename]
      exact (walk_iff ..).mpr (fun _ _ _ => rfl)
  rw [Ty.guarded,walk_sub,eq]; rfl

end Koto.SourceType
