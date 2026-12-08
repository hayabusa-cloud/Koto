import Proof.RecursionErasure

/-! Ownership observations on the existing recursive, polymorphic term syntax.
    A protected occurrence lies under a reusable binder. Koto requires an
    unrestricted free variable there even when its name occurs only once. -/
namespace Koto.RecursiveFunctions.Usage

inductive Demand where
  | absent | once | shared
  deriving DecidableEq, Repr

namespace Demand

def add : Demand → Demand → Demand
  | .absent, b => b
  | a, .absent => a
  | _, _ => .shared

def mul : Demand → Demand → Demand
  | .absent, _ | _, .absent => .absent
  | .once, b => b
  | a, .once => a
  | .shared, .shared => .shared

@[simp] theorem add_zero (a : Demand) : add a .absent = a := by cases a <;> rfl
@[simp] theorem zero_add (a : Demand) : add .absent a = a := rfl
@[simp] theorem mul_zero (a : Demand) : mul a .absent = .absent := by cases a <;> rfl
@[simp] theorem zero_mul (a : Demand) : mul .absent a = .absent := rfl
@[simp] theorem mul_one (a : Demand) : mul a .once = a := by cases a <;> rfl
@[simp] theorem one_mul (a : Demand) : mul .once a = a := by cases a <;> rfl
theorem add_comm (a b : Demand) : add a b = add b a := by cases a <;> cases b <;> rfl
theorem mul_comm (a b : Demand) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem add_interchange (a b c d : Demand) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem mul_add (c a b : Demand) : mul c (add a b) = add (mul c a) (mul c b) := by
  cases c <;> cases a <;> cases b <;> rfl
theorem mul_exchange (a b c : Demand) : mul a (mul b c) = mul b (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

end Demand

def extend (head : α) (tail : Nat → α) : Nat → α
  | 0 => head
  | i+1 => tail i

def mark (i j : Nat) : Demand := if i = j then .once else .absent

def demand : Term → (Nat → Demand) → Demand
  | .var i, ρ => ρ i
  | .unit, _ => .absent
  | .lam b, ρ => .mul .shared (demand b (extend .absent ρ))
  | .recFun b, ρ => .mul .shared (demand b (extend .absent (extend .absent ρ)))
  | .app f x, ρ => .add (demand f ρ) (demand x ρ)
  | .tabs b, ρ => .mul .shared (demand b ρ)
  | .inst b, ρ => demand b ρ

private theorem lift_rename (ρ : Nat → Demand) (r : Nat → Nat) :
    extend .absent ρ ∘ under r = extend .absent (ρ ∘ r) := by funext i; cases i <;> rfl

theorem rename (e : Term) (r : Nat → Nat) (ρ : Nat → Demand) :
    demand (e.rename r) ρ = demand e (ρ ∘ r) := by
  induction e generalizing r ρ <;> simp_all [Term.rename,demand,lift_rename]

private theorem lift_sub (s : Nat → Term) (ρ : Nat → Demand) :
    (fun i => demand (Term.liftSub s i) (extend .absent ρ)) =
      extend .absent (fun i => demand (s i) ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact rename (s i) Nat.succ (extend .absent ρ)

/-- Simultaneous substitution accounts for every supplied term and every
    outside owner. The substitution may replace open terms beneath binders. -/
theorem substitute (e : Term) (s : Nat → Term) (ρ : Nat → Demand) :
    demand (e.sub s) ρ = demand e (fun i => demand (s i) ρ) := by
  induction e generalizing s ρ <;> simp_all [Term.sub,demand,lift_sub]

private theorem lift_add (f g : Nat → Demand) :
    extend .absent (fun i => (f i).add (g i)) =
      (fun i => (extend .absent f i).add (extend .absent g i)) := by
  funext i; cases i <;> rfl

private theorem lift_mul (c : Demand) (f : Nat → Demand) :
    extend .absent (fun i => c.mul (f i)) = (fun i => c.mul (extend .absent f i)) := by
  funext i; cases i <;> simp [extend]

theorem add (e : Term) (f g : Nat → Demand) :
    demand e (fun i => (f i).add (g i)) = (demand e f).add (demand e g) := by
  induction e generalizing f g <;> simp_all [demand,lift_add,Demand.mul_add,Demand.add_interchange]

theorem scale (e : Term) (c : Demand) (f : Nat → Demand) :
    demand e (fun i => c.mul (f i)) = c.mul (demand e f) := by
  induction e generalizing f with
  | var | unit => simp [demand]
  | lam _ ih => simp only [demand,lift_mul,ih]; exact Demand.mul_exchange ..
  | recFun _ ih => simp only [demand,lift_mul,ih]; exact Demand.mul_exchange ..
  | tabs _ ih => simp only [demand,ih]; exact Demand.mul_exchange ..
  | app _ _ hf hx => simp [demand,hf,hx,Demand.mul_add]
  | inst _ ih => exact ih f

@[simp] theorem empty (e : Term) : demand e (fun _ => .absent) = .absent := by
  simpa using scale e .absent (fun _ => .absent)

/-- Directly opening a scoped body takes its outside demand plus the demand
    of the supplied value scaled by the body's use of its parameter. -/
theorem head_use (e : Term) (supplied : Demand) (outside : Nat → Demand) :
    demand e (extend supplied outside) =
      (demand e (extend .absent outside)).add (supplied.mul (demand e (mark 0))) := by
  have split : extend supplied outside = (fun i =>
      (extend .absent outside i).add (supplied.mul (mark 0 i))) := by
    funext i; cases i <;> simp [extend,mark]
  rw [split,add,scale]

theorem open_body (e v : Term) (outside : Nat → Demand) :
    demand (e.sub (Term.push v Term.var)) outside = (demand e (extend .absent outside)).add
      ((demand v outside).mul (demand e (mark 0))) := by
  rw [substitute]
  have h : (fun i => demand (Term.push v Term.var i) outside) = extend (demand v outside) outside :=
    by funext i; cases i <;> rfl
  rw [h,head_use]

/-- Each of the three classes can be distinguished by asking whether exactly
    one claim remains, supplying at most one claim inside and outside. -/
theorem distinguish (a b : Demand) :
    (∀ outside supplied : Bool,
      let out : Demand := if outside then .once else .absent
      let arg : Demand := if supplied then .once else .absent
      (out.add (arg.mul a) = .once ↔ out.add (arg.mul b) = .once)) ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Identity on every possible ownership input characterizes one direct use.
    Necessity uses one supplied claim in an otherwise empty environment. -/
theorem linear_cut (e : Term) : (∀ supplied outside,
    demand e (extend supplied outside) = (demand e (extend .absent outside)).add supplied) ↔
    demand e (mark 0) = .once := by
  constructor
  · intro all
    have h := all .once (fun _ => .absent)
    rw [head_use] at h
    have z : extend (.absent : Demand) (fun _ => .absent) = (fun _ => .absent) := by
      funext i; cases i <;> rfl
    simpa [z] using h
  · intro single supplied outside
    rw [head_use,single,Demand.mul_one]

end Koto.RecursiveFunctions.Usage
