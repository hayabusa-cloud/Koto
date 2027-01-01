import Proof.SurfaceTyping
import Proof.RoleReduction

/-! Finite endpoint Boolean expressions elaborate into the existing conditional.
The larger operand of a comparison becomes the condition, where it occurs once. -/

namespace Koto.InequalityCheck

open Koto.Surface

def nodes : Expr → Nat
  | .literal _ | .var _ => 1
  | .choose t y n => 1 + nodes t + nodes y + nodes n

def neg (e : Expr) : Expr := .choose e (.literal (.bool false)) (.literal (.bool true))

def comparison (equal : Bool) (a b : Expr) : Expr :=
  let branch := fun x y => if equal then Expr.choose x y (neg y) else .choose x (neg y) y
  if nodes a < nodes b then branch b a else branch a b

theorem comparison_typed (equal : Bool) (a b : Expr) (ctx : Context) :
    (comparison equal a b).infer ctx = some .bool ↔
      a.infer ctx = some .bool ∧ b.infer ctx = some .bool := by
  by_cases ha : a.infer ctx = some .bool <;> by_cases hb : b.infer ctx = some .bool <;>
    cases equal <;> simp only [comparison] <;> split <;>
    simp [Expr.infer, neg, Koto.Sequence.Value.type, ha, hb]

theorem comparison_eval (equal : Bool) {a b : Expr} {env : Env} {x y : Bool}
    (ha : a.eval env = some (.bool x)) (hb : b.eval env = some (.bool y)) :
    (comparison equal a b).eval env = some (.bool (if equal then x == y else x != y)) := by
  cases equal <;> simp only [comparison] <;> split <;> cases x <;> cases y <;>
    simp [Expr.eval, neg, ha, hb]

theorem comparison_size (equal : Bool) (a b : Expr) :
    nodes (comparison equal a b) + 2 =
      (nodes a + 2) + (nodes b + 2) + min (nodes a + 2) (nodes b + 2) := by
  cases equal <;> simp only [comparison] <;> split <;> simp [nodes, neg] <;> omega

def different := comparison false

theorem different_typed (a b : Expr) (ctx : Context) :
    (different a b).infer ctx = some .bool ↔ a.infer ctx = some .bool ∧ b.infer ctx = some .bool :=
  comparison_typed false a b ctx

theorem different_eval {a b : Expr} {env : Env} {x y : Bool}
    (ha : a.eval env = some (.bool x)) (hb : b.eval env = some (.bool y)) :
    (different a b).eval env = some (.bool (x != y)) :=
  comparison_eval false ha hb

theorem different_size (a b : Expr) :
    nodes (different a b) + 2 =
      (nodes a + 2) + (nodes b + 2) + min (nodes a + 2) (nodes b + 2) :=
  comparison_size false a b

inductive Formula where
  | lit (v : Koto.Sequence.Value)
  | var (name : String)
  | complement (a : Formula)
  | conj (a b : Formula)
  | disj (a b : Formula)
  | eq (a b : Formula)
  | ne (a b : Formula)

def Formula.nodes : Formula → Nat
  | .lit _ | .var _ => 1
  | .complement a => a.nodes + 1
  | .conj a b | .disj a b | .eq a b | .ne a b => a.nodes + b.nodes + 1

def Formula.lower : Formula → Expr
  | .lit v => .literal v
  | .var s => .var s
  | .complement a => neg a.lower
  | .conj a b => .choose a.lower b.lower (.literal (.bool false))
  | .disj a b => .choose a.lower (.literal (.bool true)) b.lower
  | .eq a b => comparison true a.lower b.lower
  | .ne a b => comparison false a.lower b.lower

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
  | eq a b ha hb | ne a b ha hb =>
    simp only [Formula.lower, Formula.nodes, comparison_size]
    exact combine ha hb

end Koto.InequalityCheck

#print axioms Koto.InequalityCheck.comparison_typed
#print axioms Koto.InequalityCheck.comparison_eval
#print axioms Koto.InequalityCheck.comparison_size
#print axioms Koto.InequalityCheck.different_typed
#print axioms Koto.InequalityCheck.different_eval
#print axioms Koto.InequalityCheck.different_size
#print axioms Koto.InequalityCheck.lower_size

namespace Koto.Role.Comparison

open Reduction

def same (x y : Expr) : Expr :=
  .ite x y (.ite y (.lit false) (.lit true))

/-- The reader can keep any subtree. The two occurrences of an operand
    may have been balanced separately before the enclosing swap. -/
inductive Balance : Expr → Expr → Prop where
  | keep (e) : Balance e e
  | branch {t y n t' y' n'} (ht : Balance t t') (hy : Balance y y') (hn : Balance n n') :
      Balance (.ite t y n) (.ite t' y' n')
  | swap {t x y t' r} (ht : Balance t t') (hx : Balance x r) (hy : Balance y r)
      (lt : nodes t' < nodes r) :
      Balance (.ite t y (.ite x (.lit false) (.lit true))) (same r t')

def Joinable (x y : Expr) : Prop := ∃ r, Balance x r ∧ Balance y r

/-- The bound concerns the expanded tree at this use. A later substitution
    can change the relative sizes of the two operands. -/
theorem Balance.sound {src dst : Expr} (h : Balance src dst) :
    nodes dst ≤ nodes src ∧
    (∀ width, dst.scoped width = src.scoped width) ∧
    (∀ env, dst.eval env = src.eval env) := by
  induction h with
  | keep => exact ⟨Nat.le_refl _, fun _ => rfl, fun _ => rfl⟩
  | branch _ _ _ ht hy hn =>
    refine ⟨?_, fun width => ?_, fun env => ?_⟩
    · simp only [nodes]
      omega
    · simp only [Expr.scoped, ht.2.1, hy.2.1, hn.2.1]
    · simp only [Expr.eval, ht.2.2, hy.2.2, hn.2.2]
  | @swap t x y t' r _ _ _ lt ht hx hy =>
    refine ⟨?_, fun width => ?_, fun env => ?_⟩
    · simp only [same, nodes]
      omega
    · simp only [same, Expr.scoped, ← ht.2.1, ← hx.2.1, ← hy.2.1]
      cases t'.scoped width <;> cases r.scoped width <;> rfl
    · simp only [same, Expr.eval, ← ht.2.2, ← hx.2.2, ← hy.2.2]
      cases t'.eval env <;> cases r.eval env <;> rfl

/-- If the size did not change, no inner comparison exposed a new match. -/
theorem Balance.eq_of_size {src dst : Expr} (h : Balance src dst) (eq : nodes dst = nodes src) :
    dst = src := by
  induction h with
  | keep => rfl
  | branch ht hy hn it iy inn =>
    have := ht.sound.1
    have := hy.sound.1
    have := hn.sound.1
    simp only [nodes] at eq
    rw [it (by omega), iy (by omega), inn (by omega)]
  | swap ht hx hy lt _ _ _ =>
    have := ht.sound.1
    have := hx.sound.1
    have := hy.sound.1
    simp only [same, nodes] at eq
    omega

-- A caller can supply a negation in one slot or fill either literal.
def mayNegate : Expr → Bool
  | .slot _ => true
  | .ite _ y n =>
      (match y with | .slot _ | .lit false => true | _ => false) &&
      (match n with | .slot _ | .lit true => true | _ => false)
  | .lit _ => false

private def fixedTrue : Expr → Bool
  | .lit true => true
  | _ => false

/-- A tree used only for counting. If the caller could expose a comparison,
    charge one node for one arm. Prefer the live arm of a constant test. -/
def budget : Expr → Expr
  | .ite t y n =>
      if mayNegate n then
        if fixedTrue t then .ite (budget t) (budget y) (.lit false)
        else .ite (budget t) (.lit false) (budget n)
      else .ite (budget t) (budget y) (budget n)
  | e => e

private theorem possible {n y : Expr} {w : Nat} {a : Nat → Expr}
    (h : subst w a n = .ite y (.lit false) (.lit true)) : mayNegate n := by
  cases n with
  | lit => contradiction
  | slot => rfl
  | ite _ b c =>
    simp only [subst, Expr.ite.injEq] at h
    obtain ⟨_, hb, hc⟩ := h
    cases b <;> cases c <;> simp_all [mayNegate, subst]

private theorem pos (e : Expr) : 0 < nodes e := by cases e <;> simp only [nodes] <;> omega

-- Even a swap keeps a copy of each operand. The whole negation still
-- fits because the new test accounts for its operand.
private theorem parts {t y n out : Expr} (h : Balance (.ite t y n) out) :
    ∃ t' y' n', Balance t t' ∧ Balance y y' ∧ Balance n n' ∧
      2 + nodes t' + nodes y' ≤ nodes out ∧ 2 + nodes t' + nodes n' ≤ nodes out ∧
      (1 + nodes t' + nodes y' + nodes n' ≤ nodes out ∨
       ∃ x, n = .ite x (.lit false) (.lit true) ∧ Joinable x y) := by
  cases h with
  | keep =>
    exact ⟨t, y, n, .keep _, .keep _, .keep _, by simp only [nodes]; have := pos n; omega,
      by simp only [nodes]; have := pos y; omega, .inl (Nat.le_refl _)⟩
  | @branch _ _ _ t' y' n' ht hy hn =>
    exact ⟨_, _, _, ht, hy, hn, by simp only [nodes]; have := pos n'; omega,
      by simp only [nodes]; have := pos y'; omega, .inl (Nat.le_refl _)⟩
  | @swap _ x _ t' r ht hx hy _ =>
    refine ⟨_, _, _, ht, hy, .branch hx (.keep _) (.keep _), ?_, ?_,
      .inr ⟨x, rfl, r, hx, hy⟩⟩
    all_goals simp only [same, nodes]; have := pos t'; omega

/-- Changing just one occurrence of x can lose a swap in the caller.
    For every balancing of the mismatched arms, the original comparison
    can save at least the balanced cost of y minus the cost of the test. -/
theorem comparison_gap {t x y out : Expr} (different : ¬ Joinable x y)
    (h : Balance (.ite t y (.ite x (.lit false) (.lit true))) out) :
    ∃ original y', Balance (same t x) original ∧ Balance y y' ∧
      nodes original + nodes y' ≤ nodes out + nodes t := by
  obtain ⟨t', y', n', ht, hy, hn, _, _, arms⟩ := parts h
  have all := arms.resolve_right (by simp [different])
  obtain ⟨x', f, b, hx, _, _, _, _, neg⟩ := parts hn
  have both := neg.resolve_right (by simp)
  have := pos f
  have := pos b
  have := ht.sound.1
  by_cases lt : nodes t' < nodes x'
  · exact ⟨_, _, .swap ht hx hx lt, hy, by simp only [same, nodes]; omega⟩
  · exact ⟨_, _, .branch ht hx (.branch hx (.keep _) (.keep _)), hy,
      by simp only [nodes]; omega⟩

/-- Give each parameter any lower bound on its own balanced size. Both
    the budget and each individual projection fit every caller orientation,
    including comparisons that become visible only after substitution. -/
theorem budget_bound {w : Nat} {a b : Nat → Expr}
    (bound : ∀ i r, Balance (a i) r → nodes (b i) ≤ nodes r)
    (e : Expr) {out : Expr} (h : Balance (subst w a e) out) :
    nodes (subst w b (budget e)) ≤ nodes out ∧
    ∀ i, 0 < uses i e → nodes (subst w b (.slot i)) ≤ nodes out := by
  induction e generalizing out with
  | lit v =>
    cases h
    exact ⟨Nat.le_refl _, fun _ h => False.elim (Nat.lt_irrefl 0 h)⟩
  | slot j =>
    have hj : nodes (subst w b (.slot j)) ≤ nodes out := by
      by_cases lt : j < w
      · simp only [subst, lt, ite_true] at h ⊢
        exact bound j _ h
      · simp only [subst, lt, ite_false] at h ⊢
        cases h
        exact Nat.le_refl _
    exact ⟨hj, fun i hi => by
      by_cases eq : j = i
      · exact eq ▸ hj
      · simp [uses, eq] at hi⟩
  | ite t y n ht hy hn =>
    obtain ⟨t', y', n', st, sy, sn, ly, ln, all⟩ := parts h
    obtain ⟨ct, pt⟩ := ht st
    obtain ⟨cy, py⟩ := hy sy
    obtain ⟨cn, pn⟩ := hn sn
    constructor
    · rw [budget]
      split
      · split <;> simp only [subst, nodes] <;> omega
      · have := all.resolve_right fun ⟨_, eq, _⟩ => by have := possible eq; contradiction
        simp only [subst, nodes]
        omega
    · intro i hi
      simp only [uses] at hi
      have := pt i
      have := py i
      have := pn i
      omega

/-- A rewrite at or below this size cannot shrink by going back to
    the helper body, even if every argument and comparison is balanced. -/
theorem budget_min {w : Nat} {a : Nat → Expr} {e out : Expr}
    (h : Balance (subst w a e) out) : nodes (budget e) ≤ nodes out := by
  have unit (t : Expr) : subst w Expr.slot t = t := by
    induction t <;> simp_all [subst]
  have lower := (budget_bound (b := Expr.slot) (fun _ r _ => pos r) e h).1
  rwa [unit] at lower

/-- One entry per charged occurrence, including repeated uses of the same slot. -/
structure Cost where
  minimum : Nat
  slots : List Nat

private def occurrences : Expr → List Nat
  | .lit _ => []
  | .slot i => [i]
  | .ite t y n => occurrences t ++ occurrences y ++ occurrences n

def cost (e : Expr) : Cost := ⟨nodes e, occurrences e⟩

def Cost.applyArgs (c : Cost) (w : Nat) (a : Nat → Cost) : Cost :=
  let arg := fun i => if i < w then a i else cost (.slot i)
  ⟨c.minimum + (c.slots.map fun i => (arg i).minimum - 1).sum,
   c.slots.flatMap fun i => (arg i).slots⟩

/-- A size and a list of slots suffice to instantiate a budget at the next call. -/
theorem cost_subst (w : Nat) (a : Nat → Expr) (e : Expr) :
    (cost e).applyArgs w (cost ∘ a) = cost (subst w a e) := by
  induction e with
  | lit => simp [Cost.applyArgs, cost, occurrences, subst]
  | slot i =>
    have := pos (a i)
    by_cases h : i < w <;> simp [Cost.applyArgs, cost, occurrences, nodes, subst, h]
    omega
  | ite t y n ht hy hn =>
    simp only [Cost.applyArgs, cost, nodes, occurrences, Cost.mk.injEq] at ht hy hn
    simp only [Cost.applyArgs, cost, occurrences, nodes, subst, List.map_append,
      List.sum_append, List.flatMap_append, Cost.mk.injEq]
    exact ⟨by omega, by rw [ht.2, hy.2, hn.2]⟩

/-- The lower bound holds in every subsequent caller. -/
def Bounds (lo src : Expr) : Prop :=
  ∀ {w : Nat} {a b : Nat → Expr} {out : Expr},
    (∀ i r, Balance (a i) r → nodes (b i) ≤ nodes r) →
    Balance (subst w a src) out → nodes (subst w b lo) ≤ nodes out

theorem bounds_budget (e : Expr) : Bounds (budget e) e :=
  fun lower h => (budget_bound lower e h).1

private theorem nested {w : Nat} {e : Expr} (he : e.scoped w)
    (a : Nat → Expr) (k : Nat) (b : Nat → Expr) :
    subst k b (subst w a e) = subst w (subst k b ∘ a) e := by
  induction e with
  | lit => rfl
  | slot i =>
    simp [Expr.scoped] at he
    simp [subst, he]
  | ite _ _ _ ht hy hn =>
    simp only [Expr.scoped, Bool.and_eq_true] at he
    simp only [subst, ht he.1.1, hy he.1.2, hn he.2]

/-- Passing through another open helper preserves the bound, even when
    its proposed replacement no longer mentions some of the arguments. -/
theorem Bounds.call {lo src : Expr} {w : Nat} {a b : Nat → Expr}
    (h : Bounds lo src) (hl : lo.scoped w) (hs : src.scoped w)
    (args : ∀ i, Bounds (b i) (a i)) :
    Bounds (subst w b lo) (subst w a src) := by
  intro k x y out lower run
  rw [nested hs] at run
  rw [nested hl]
  exact h (fun i _ hi => args i lower hi) run

private theorem smallest (e : Expr) :
    ∃ s, Balance e s ∧ ∀ r, Balance e r → nodes s ≤ nodes r := by
  suffices aux : ∀ n r, Balance e r → nodes r = n →
      ∃ s, Balance e s ∧ ∀ p, Balance e p → nodes s ≤ nodes p from
    aux _ _ (.keep e) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r hr size
    by_cases h : ∃ p, Balance e p ∧ nodes p < nodes r
    · obtain ⟨p, hp, lt⟩ := h
      exact ih (nodes p) (by omega) p hp rfl
    · exact ⟨r, hr, fun p hp => Nat.le_of_not_gt fun lt => h ⟨p, hp, lt⟩⟩

-- A caller can surround one operand with any number of "&& true" tests.
def andTrue : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => .ite (andTrue n e) (.lit true) (.lit false)

theorem andTrue_preserves (n : Nat) (e : Expr) :
    (∀ w, (andTrue n e).scoped w = e.scoped w) ∧
    (∀ env, (andTrue n e).eval env = e.eval env) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro w; simp [andTrue, Expr.scoped, ih.1]
    · intro env; simp [andTrue, Expr.eval, ih.2]

private theorem andTrue_nodes (n : Nat) (e : Expr) :
    nodes (andTrue n e) = 3 * n + nodes e := by
  induction n <;> simp [andTrue, nodes, *] <;> omega

private theorem andTrue_balance (n : Nat) (e r : Expr) :
    Balance (andTrue n e) r ↔ ∃ p, Balance e p ∧ r = andTrue n p := by
  induction n generalizing r with
  | zero => simp [andTrue]
  | succ n ih =>
    rw [andTrue]
    constructor
    · intro h
      cases h with
      | keep => exact ⟨e, .keep _, rfl⟩
      | branch ht hy hn =>
        cases hy
        cases hn
        obtain ⟨p, hp, rfl⟩ := (ih _).mp ht
        exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact .branch ((ih _).mpr ⟨p, hp, rfl⟩) (.keep _) (.keep _)

/-- Repeating the same value-preserving test on both occurrences can
    incur unbounded extra cost exactly when they have no common balance. -/
theorem context_gap (x y t : Expr) :
    (∀ margin : Nat, ∃ n best, Balance (same t (andTrue n x)) best ∧
      ∀ out, Balance (.ite t (andTrue n y) (.ite (andTrue n x) (.lit false) (.lit true))) out →
        nodes best + margin < nodes out) ↔ ¬ Joinable x y := by
  constructor
  · rintro gap ⟨q, hx, hy⟩
    obtain ⟨n, best, hb, far⟩ := gap (nodes (same q t))
    obtain ⟨_, _, _, _, hg, _, lower, _⟩ := parts hb
    obtain ⟨p, _, rfl⟩ := (andTrue_balance _ _ _).mp hg
    have left := (andTrue_balance n x _).mpr ⟨q, hx, rfl⟩
    have right := (andTrue_balance n y _).mpr ⟨q, hy, rfl⟩
    by_cases lt : nodes t < nodes (andTrue n q)
    · have := far _ (.swap (.keep _) left right lt)
      simp only [same, nodes, andTrue_nodes] at lower this
      omega
    · have := far _ (.branch (.keep _) right (.branch left (.keep _) (.keep _)))
      simp only [same, nodes, andTrue_nodes] at lower lt this
      omega
  · intro different margin
    let n := nodes t + margin
    have ne : ¬ Joinable (andTrue n x) (andTrue n y) := by
      rintro ⟨r, hx, hy⟩
      obtain ⟨p, hp, rfl⟩ := (andTrue_balance _ _ _).mp hx
      obtain ⟨q, hq, eq⟩ := (andTrue_balance _ _ _).mp hy
      have inj (i : Nat) : andTrue i p = andTrue i q → p = q := by
        induction i with
        | zero => exact id
        | succ i ih => simpa [andTrue] using ih
      exact different ⟨q, inj n eq ▸ hp, hq⟩
    obtain ⟨best, hb, least⟩ := smallest (same t (andTrue n x))
    refine ⟨n, best, hb, fun out h => ?_⟩
    obtain ⟨r, v, hr, hv, gap⟩ := comparison_gap ne h
    obtain ⟨p, _, rfl⟩ := (andTrue_balance _ _ _).mp hv
    rw [andTrue_nodes] at gap
    have := pos p
    have := least r hr
    omega

private theorem subst_balanced {a b : Nat → Expr} (w) (h : ∀ i, Balance (a i) (b i)) (e : Expr) :
    Balance (subst w a e) (subst w b e) := by
  induction e with
  | lit => exact .keep _
  | slot i => simp only [subst]; split; exact h i; exact .keep _
  | ite _ _ _ ht hy hn => exact .branch ht hy hn

-- Both calls keep the same arms. If the original test was small enough
-- to swap, a test of equal or smaller size can make the same swap.
private theorem replace_test {t u y n r : Expr}
    (h : ∀ {q}, Balance t q → ∃ p, Balance u p ∧ nodes p ≤ nodes q)
    (hr : Balance (.ite t y n) r) :
    ∃ s, Balance (.ite u y n) s ∧ nodes s ≤ nodes r := by
  cases hr with
  | keep =>
    obtain ⟨p, hp, le⟩ := h (.keep _)
    refine ⟨_, .branch hp (.keep _) (.keep _), ?_⟩
    simp only [nodes]
    omega
  | branch ht hy hn =>
    obtain ⟨p, hp, le⟩ := h ht
    refine ⟨_, .branch hp hy hn, ?_⟩
    simp only [nodes]
    omega
  | swap ht hx hy lt =>
    obtain ⟨p, hp, le⟩ := h ht
    refine ⟨_, .swap hp hx hy (Nat.lt_of_le_of_lt le lt), ?_⟩
    simp only [same, nodes]
    omega

/-- A local check for a replacement of one output bit. -/
inductive Fits (w : Nat) : Expr → Expr → Prop where
  | within {src dst} (h : Reduction.fits w (budget src) dst) : Fits w src dst
  | project {src i} (h : 0 < uses i src) : Fits w src (.slot i)
  | test {t u y n} (h : Fits w t u) : Fits w (.ite t y n) (.ite u y n)

/-- For every way of balancing the original call, the replacement admits
    a tree of at most that size. No bound on the arguments is needed. -/
theorem Fits.call {w : Nat} {src dst : Expr} (h : Fits w src dst)
    (a : Nat → Expr) {r : Expr} (hr : Balance (subst w a src) r) :
    ∃ s, Balance (subst w a dst) s ∧ nodes s ≤ nodes r := by
  obtain ⟨b, hb⟩ := Classical.skolem.mp fun i => smallest (a i)
  have arg := subst_balanced w fun i => (hb i).1
  have lower := @budget_bound w a b (fun i => (hb i).2)
  induction h generalizing r with
  | within ok =>
    exact ⟨_, arg _, Nat.le_trans ((Reduction.fits_iff _ _ _).mp ok b) (lower _ hr).1⟩
  | project used => exact ⟨_, arg _, (lower _ hr).2 _ used⟩
  | test _ ih => exact replace_test ih hr

/-- For the selected retry stage, label a conditional by its declaration
    and stage when its size exceeds the alternative's lower bound. -/
inductive Origins where
  | leaf
  | ite (owner : Option Nat) (test yes no : Origins)

namespace Origins

def first : Origins → List Nat
  | .leaf => []
  | .ite (some i) _ _ _ => [i]
  | .ite none t y n => t.first ++ y.first ++ n.first

-- Record all labels on each path, independently of the retry traversal.
def paths : Origins → List (List Nat)
  | .leaf => [[]]
  | .ite o t y n => (t.paths ++ y.paths ++ n.paths).map (o.toList ++ ·)

private theorem nonempty (t : Origins) : t.paths ≠ [] := by
  induction t <;> simp_all [paths]

theorem first_iff (t : Origins) (i : Nat) :
    i ∈ t.first ↔ ∃ p ∈ t.paths, p.head? = some i := by
  induction t with
  | leaf => simp [first, paths]
  | ite o t y n ht hy hn =>
    cases o with
    | none =>
      simp only [paths, Option.toList, List.nil_append, first,
        List.mem_append, ht, hy, hn]
      grind
    | some j =>
      have : ∃ p, p ∈ t.paths := List.exists_mem_of_ne_nil _ (nonempty t)
      simp [first, paths]
      grind

/-- A retry consumes at least one previously available label,
    even if the same helper occurs along many paths. -/
theorem progress (t : Origins) (remaining : List Nat)
    (fresh : ∀ i ∈ t.first, i ∈ remaining) (h : t.first ≠ []) :
    (remaining.filter (fun i => i ∉ t.first)).length < remaining.length := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
  refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) ?_
  intro eq
  have kept := List.length_filter_eq_length_iff.mp eq i (fresh _ hi)
  simp [hi] at kept

end Origins

namespace Calls

-- Newest first. A declaration reads only helpers declared before it.
structure Decl where
  name : Nat
  calls : List Nat

def needed : List Decl → List Nat → List Nat
  | [], roots => roots
  | d :: ds, roots => needed ds (if d.name ∈ roots then d.calls ++ roots else roots)

variable {α : Type}

-- A plan supplies each declaration's body as a function of its callees.
-- Ordinary helpers use the same body in both plans.
abbrev Plan (α : Type) := Nat → List α → α

def bindings (base : Nat → α) (p : Plan α) : List Decl → Nat → α
  | [], i => base i
  | d :: ds, i =>
    let earlier := bindings base p ds
    if i = d.name then p i (d.calls.map earlier) else earlier i

variable (base : Nat → α) (ds : List Decl) (roots : List Nat)

private theorem agree {p q : Plan α} (h : ∀ i ∈ needed ds roots, p i = q i) :
    ∀ i ∈ roots, p i = q i ∧ bindings base p ds i = bindings base q ds i := by
  induction ds generalizing roots with
  | nil => exact fun i hi => ⟨h i hi, rfl⟩
  | cons d ds ih =>
    intro i hi
    rw [needed] at h
    have eq := ih _ h
    have here := eq i (by split <;> simp [hi])
    refine ⟨here.1, ?_⟩
    simp only [bindings]
    split
    · rename_i e
      have mem : d.name ∈ roots := e ▸ hi
      rw [here.1]
      congr 1
      exact List.map_congr_left fun j hj => (eq j (by simp [mem, hj])).2
    · exact here.2

def restore (names : List Nat) (written chosen : Plan α) : Plan α :=
  fun i => if i ∈ names then written i else chosen i

/-- Recover an expression's original bindings without disturbing any
    other use whose shared dependencies already have the same bodies. -/
theorem frame (other : List Nat) (written chosen : Plan α)
    (shared : ∀ i ∈ needed ds roots, i ∈ needed ds other → written i = chosen i) :
    let mixed := restore (needed ds roots) written chosen
    roots.map (bindings base mixed ds) = roots.map (bindings base written ds) ∧
    other.map (bindings base mixed ds) = other.map (bindings base chosen ds) := by
  intro mixed
  constructor
  · have h : ∀ i ∈ needed ds roots, mixed i = written i := by
      intro i hi
      simp [mixed, restore, hi]
    exact List.map_congr_left fun i hi => (agree base ds roots h i hi).2
  · have h : ∀ i ∈ needed ds other, mixed i = chosen i := by
      intro i hi
      by_cases mem : i ∈ needed ds roots <;> simp [mixed, restore, mem, shared, hi]
    exact List.map_congr_left fun i hi => (agree base ds other h i hi).2

/-- If the two plans give the caller different bindings, restoring its
    dependencies consumes at least one remaining declaration. -/
theorem progress (written chosen : Plan α) (remaining : List Nat)
    (fixed : ∀ i ∉ remaining, written i = chosen i)
    (different : roots.map (bindings base written ds) ≠ roots.map (bindings base chosen ds)) :
    (remaining.filter (fun i => i ∉ needed ds roots)).length < remaining.length := by
  refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) ?_
  intro eq
  apply different
  have h : ∀ i ∈ needed ds roots, written i = chosen i := by
    intro i hi
    apply fixed i
    intro mem
    have kept := List.length_filter_eq_length_iff.mp eq i mem
    simp [hi] at kept
  exact List.map_congr_left fun i hi => (agree base ds roots h i hi).2

end Calls

end Koto.Role.Comparison

#print axioms Koto.Role.Comparison.Balance.sound
#print axioms Koto.Role.Comparison.Balance.eq_of_size
#print axioms Koto.Role.Comparison.comparison_gap
#print axioms Koto.Role.Comparison.andTrue_preserves
#print axioms Koto.Role.Comparison.context_gap
#print axioms Koto.Role.Comparison.budget_bound
#print axioms Koto.Role.Comparison.budget_min
#print axioms Koto.Role.Comparison.cost_subst
#print axioms Koto.Role.Comparison.bounds_budget
#print axioms Koto.Role.Comparison.Bounds.call
#print axioms Koto.Role.Comparison.Fits.call
#print axioms Koto.Role.Comparison.Origins.first_iff
#print axioms Koto.Role.Comparison.Origins.progress
#print axioms Koto.Role.Comparison.Calls.frame
#print axioms Koto.Role.Comparison.Calls.progress
