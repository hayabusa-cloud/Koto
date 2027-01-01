import Proof.Role

/-! Check pure helpers one output bit at a time. Count nodes after simultaneous
    substitution and compare results on the input slots each bit reads. -/
namespace Koto.Role.Reduction

def nodes : Expr → Nat
  | .lit _ | .slot _ => 1
  | .ite t y n => 1 + nodes t + nodes y + nodes n

def uses (i : Nat) : Expr → Nat
  | .lit _ => 0
  | .slot j => if j = i then 1 else 0
  | .ite t y n => uses i t + uses i y + uses i n

def subst (width : Nat) (arg : Nat → Expr) : Expr → Expr
  | .lit b => .lit b
  | .slot i => if i < width then arg i else .slot i
  | .ite t y n => .ite (subst width arg t) (subst width arg y) (subst width arg n)

private theorem positive (e : Expr) : 0 < nodes e := by
  cases e <;> simp only [nodes] <;> omega

private theorem start (arg : Nat → Expr) (e : Expr) : subst 0 arg e = e := by
  induction e <;> simp_all [subst]

private theorem step (width : Nat) (arg : Nat → Expr) (e : Expr) :
    nodes (subst (width + 1) arg e) =
      nodes (subst width arg e) + uses width e * (nodes (arg width) - 1) := by
  induction e with
  | lit => simp [subst, uses]
  | slot j =>
    by_cases h : j = width
    · subst j
      have := positive (arg width)
      simp [subst, uses, nodes]
      omega
    · have lt : j < width + 1 ↔ j < width := by omega
      simp [subst, uses, h, lt]
  | ite t y n ht hy hn =>
    simp only [subst, nodes, uses, Nat.add_mul, ht, hy, hn]
    omega

private theorem probe {i width : Nat} (hi : i < width) (v e : Expr) :
    nodes (subst width (fun j => if j = i then v else .slot j) e) =
      nodes e + uses i e * (nodes v - 1) := by
  induction e with
  | lit => simp [subst, uses]
  | slot j =>
    by_cases h : j = i
    · subst j
      have := positive v
      simp [subst, uses, nodes, hi]
      omega
    · simp [subst, uses, h]
  | ite t y n ht hy hn =>
    simp only [subst, nodes, uses, Nat.add_mul, ht, hy, hn]
    omega

def fits (width : Nat) (src dst : Expr) : Bool :=
  decide (nodes dst ≤ nodes src) &&
    (List.range width).all fun i => decide (uses i dst ≤ uses i src)

/-- A local size comparison and one use count per slot are necessary and
    sufficient for every simultaneous substitution, with no bound on arguments. -/
theorem fits_iff (width : Nat) (src dst : Expr) :
    fits width src dst = true ↔ ∀ arg,
      nodes (subst width arg dst) ≤ nodes (subst width arg src) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨base, slots⟩ arg
    induction width with
    | zero => simpa only [start] using base
    | succ n ih =>
      rw [step, step]
      exact Nat.add_le_add (ih fun i hi => slots i (by omega))
        (Nat.mul_le_mul_right _ (slots n (by omega)))
  · intro bound
    constructor
    · have id (e : Expr) : subst width Expr.slot e = e := by
        induction e <;> simp_all [subst]
      simpa only [id] using bound Expr.slot
    · intro i hi
      -- A single duplicated input can outweigh the entire original tree.
      let big := Expr.ite src src src
      have h := bound (fun j => if j = i then big else .slot j)
      rw [probe hi, probe hi] at h
      apply Nat.le_of_not_gt
      intro bad
      change uses i src + 1 ≤ uses i dst at bad
      have many := Nat.mul_le_mul_right (nodes big - 1) bad
      rw [Nat.add_mul, Nat.one_mul] at many
      have larger : nodes src < nodes big - 1 := by
        have := positive src
        simp only [big, nodes]
        omega
      omega

def check (width : Nat) : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => fits width x y && check width xs ys
  | _, _ => false

def NoLarger (width : Nat) : List Expr → List Expr → Prop
  | [], [] => True
  | x :: xs, y :: ys =>
    (∀ arg, nodes (subst width arg y) ≤ nodes (subst width arg x)) ∧ NoLarger width xs ys
  | _, _ => False

theorem check_iff (width : Nat) (src dst : List Expr) :
    check width src dst = true ↔ NoLarger width src dst := by
  induction src generalizing dst with
  | nil => cases dst <;> simp [check, NoLarger]
  | cons x xs ih => cases dst <;> simp [check, NoLarger, fits_iff, ih]

/-- Read positions from both trees, including any extra slot introduced by a rewrite. -/
def mask (width : Nat) (x y : Expr) : Bits :=
  (List.range width).map fun i => decide (0 < uses i x + uses i y)

-- Keep the original slot numbers. Only marked positions introduce a choice.
private def everyOn : Bits → (Bits → Bool) → Bool
  | [], p => p []
  | false :: ms, p => everyOn ms (fun bs => p (false :: bs))
  | true :: ms, p =>
    everyOn ms (fun bs => p (false :: bs)) && everyOn ms (fun bs => p (true :: bs))

private theorem everyOn_iff (ms : Bits) (p : Bits → Bool) :
    everyOn ms p = true ↔ ∀ bs : Bits, bs.length = ms.length →
      p (List.zipWith (· && ·) ms bs) = true := by
  induction ms generalizing p with
  | nil => simp [everyOn]
  | cons m ms ih =>
    cases m <;> simp only [everyOn, Bool.and_eq_true, ih] <;> constructor
    · rintro h (_ | ⟨b, bs⟩) len
      · simp at len
      · simpa using h bs (by simpa using len)
    · intro h bs len
      simpa using h (false :: bs) (by simp [len])
    · rintro ⟨h₀, h₁⟩ (_ | ⟨_ | _, bs⟩) len <;> simp at len
      · simpa using h₀ bs len
      · simpa using h₁ bs len
    · intro h
      exact ⟨fun bs len => by simpa using h (false :: bs) (by simp [len]),
        fun bs len => by simpa using h (true :: bs) (by simp [len])⟩

private theorem eval_mask (ms bs : Bits) (e : Expr)
    (covers : ∀ i, i < bs.length → 0 < uses i e → ms[i]? = some true) :
    e.eval (List.zipWith (· && ·) ms bs) = e.eval bs := by
  induction e with
  | lit => rfl
  | slot i =>
    simp only [Expr.eval, List.getElem?_zipWith]
    by_cases h : i < bs.length
    · rw [covers i h (by simp [uses]), List.getElem?_eq_getElem h]
      simp
    · rw [List.getElem?_eq_none (by omega : bs.length ≤ i)]
      cases ms[i]? <;> rfl
  | ite t y n ht hy hn =>
    simp only [uses] at covers
    simp only [Expr.eval, ht (fun i hi pos => covers i hi (by omega)),
      hy (fun i hi pos => covers i hi (by omega)), hn (fun i hi pos => covers i hi (by omega))]

deriving instance DecidableEq for Expr

def equalBit (width : Nat) (x y : Expr) : Bool :=
  if x = y then true else
    everyOn (mask width x y) fun bs => x.eval bs == y.eval bs

theorem equalBit_iff (width : Nat) (x y : Expr) :
    equalBit width x y = true ↔ ∀ bs : Bits, bs.length = width → x.eval bs = y.eval bs := by
  unfold equalBit
  split
  · subst y
    simp
  rw [everyOn_iff]
  have len : (mask width x y).length = width := by simp [mask]
  rw [len]
  apply forall_congr'
  intro bs
  apply forall_congr'
  intro h
  have read (i) (hi : i < bs.length) (hu : 0 < uses i x + uses i y) :
      (mask width x y)[i]? = some true := by
    simp [mask, show i < width from h ▸ hi, hu]
  rw [beq_iff_eq, eval_mask _ bs x (fun i hi hu => read i hi (by omega)),
    eval_mask _ bs y (fun i hi hu => read i hi (by omega))]

def agree (width : Nat) : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => equalBit width x y && agree width xs ys
  | _, _ => false

/-- Each output may need a different set of inputs. Equality on its projections
    is equivalent to equality of the entire result at every argument. -/
theorem agree_iff (width : Nat) (xs ys : List Expr) :
    agree width xs ys = true ↔ ∀ bs : Bits, bs.length = width →
      xs.map (Expr.eval bs) = ys.map (Expr.eval bs) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [agree]
    | cons y ys =>
      simp [agree]
      exact ⟨List.replicate width false, by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [agree]
      exact ⟨List.replicate width false, by simp⟩
    | cons y ys =>
      simp only [agree, Bool.and_eq_true, equalBit_iff, ih, List.map, List.cons.injEq]
      simp only [forall_and]

end Koto.Role.Reduction
