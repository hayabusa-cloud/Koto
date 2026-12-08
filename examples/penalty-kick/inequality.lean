import Proof.SurfaceTyping

/-! Finite endpoint Boolean expressions elaborate into the existing conditional.
The larger operand of an inequality becomes the condition, where it occurs once. -/

namespace Koto.InequalityCheck

open Koto.Surface

def nodes : Expr → Nat
  | .literal _ | .var _ => 1
  | .choose t y n => 1 + nodes t + nodes y + nodes n

def neg (e : Expr) : Expr := .choose e (.literal (.bool false)) (.literal (.bool true))

def different (a b : Expr) : Expr :=
  if nodes a < nodes b then .choose b (neg a) a else .choose a (neg b) b

theorem different_typed (a b : Expr) (ctx : Context) :
    (different a b).infer ctx = some .bool ↔ a.infer ctx = some .bool ∧ b.infer ctx = some .bool := by
  by_cases ha : a.infer ctx = some .bool <;> by_cases hb : b.infer ctx = some .bool <;>
    unfold different <;> split <;> simp [Expr.infer, neg, Koto.Sequence.Value.type, ha, hb]

theorem different_eval {a b : Expr} {env : Env} {x y : Bool}
    (ha : a.eval env = some (.bool x)) (hb : b.eval env = some (.bool y)) :
    (different a b).eval env = some (.bool (x != y)) := by
  unfold different
  split <;> cases x <;> cases y <;> simp [Expr.eval, neg, ha, hb]

theorem different_size (a b : Expr) :
    nodes (different a b) + 2 =
      (nodes a + 2) + (nodes b + 2) + min (nodes a + 2) (nodes b + 2) := by
  unfold different
  split <;> simp only [nodes, neg] <;> omega

inductive Formula where
  | lit (v : Koto.Sequence.Value)
  | var (name : String)
  | complement (a : Formula)
  | conj (a b : Formula)
  | disj (a b : Formula)
  | ne (a b : Formula)

def Formula.nodes : Formula → Nat
  | .lit _ | .var _ => 1
  | .complement a => a.nodes + 1
  | .conj a b | .disj a b | .ne a b => a.nodes + b.nodes + 1

def Formula.lower : Formula → Expr
  | .lit v => .literal v
  | .var s => .var s
  | .complement a => neg a.lower
  | .conj a b => .choose a.lower b.lower (.literal (.bool false))
  | .disj a b => .choose a.lower (.literal (.bool true)) b.lower
  | .ne a b => different a.lower b.lower

private theorem combine {x y m n : Nat} (hx : x ≤ 3 * (m * m)) (hy : y ≤ 3 * (n * n)) :
    x + y + min x y ≤ 3 * ((m + n + 1) * (m + n + 1)) := by
  have cross : min x y ≤ 3 * (m * n) := by
    by_cases h : m ≤ n
    · exact Nat.le_trans (Nat.min_le_left x y)
        (Nat.le_trans hx (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left m h)))
    · have h' : n ≤ m := by omega
      exact Nat.le_trans (Nat.min_le_right x y)
        (Nat.le_trans hy (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right n h')))
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- Count the expanded conditional tree, including both occurrences of the
smaller operand. The bound applies before value specialization. -/
theorem lower_size (e : Formula) : nodes e.lower + 2 ≤ 3 * (e.nodes * e.nodes) := by
  induction e with
  | lit | var => exact Nat.le_refl 3
  | complement a ih =>
    simp only [Formula.lower, Formula.nodes, nodes, neg, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  | conj a b ha hb | disj a b ha hb =>
    have bound := combine ha hb
    simp only [Formula.lower, Formula.nodes, nodes]
    omega
  | ne a b ha hb =>
    simp only [Formula.lower, Formula.nodes, different_size]
    exact combine ha hb

end Koto.InequalityCheck

#print axioms Koto.InequalityCheck.different_typed
#print axioms Koto.InequalityCheck.different_eval
#print axioms Koto.InequalityCheck.different_size
#print axioms Koto.InequalityCheck.lower_size
