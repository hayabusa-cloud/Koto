import Proof.Repair

/-! Short-circuit control for one immutable offer. PC 0 refuses, PC 1
accepts. Every other PC addresses a row at PC - 2. -/
namespace Koto.Repair

variable {A : Type}

inductive Guard (A : Type) where
  | test (a : A)
  | both (left right : Guard A)
  | either (left right : Guard A)

abbrev Word (A : Type) := List (A × Bool)

def direct (v : A → Bool) : Guard A → Bool × Word A
  | .test a => (v a, [(a, v a)])
  | .both g h =>
    let (b, w) := direct v g
    if b then ((direct v h).1, w ++ (direct v h).2) else (false, w)
  | .either g h =>
    let (b, w) := direct v g
    if b then (true, w) else ((direct v h).1, w ++ (direct v h).2)

def accepts (v : A → Bool) : Guard A → Prop
  | .test a => v a = true
  | .both a b => accepts v a ∧ accepts v b
  | .either a b => accepts v a ∨ accepts v b

theorem decision (v : A → Bool) (g : Guard A) :
    (direct v g).1 = true ↔ accepts v g := by
  induction g with
  | test => rfl
  | both g h l r | either g h l r =>
    cases e : (direct v g).1 <;> simp [accepts, direct, ← l, ← r, e]

structure Row (A : Type) where
  probe : A
  yes : Nat
  no : Nat

def width : Guard A → Nat
  | .test _ => 1
  | .both g h | .either g h => width g + width h

/-- Absolute labels. Only the selected subtree is entered. -/
def emit : Guard A → Nat → Nat → Nat → List (Row A)
  | .test a, _, y, n => [⟨a,y,n⟩]
  | .both g h, pc, y, n =>
    emit g pc (pc + width g) n ++ emit h (pc + width g) y n
  | .either g h, pc, y, n =>
    emit g pc y (pc + width g) ++ emit h (pc + width g) y n

theorem rows (g : Guard A) (pc y n) : (emit g pc y n).length = width g := by
  induction g generalizing pc y n <;> simp_all [width,emit]

def branch (b : Bool) (y n : Nat) := if b then y else n

/-- An execution records exactly the fetches, predicate results and
branches, with arbitrary residual code at the chosen exit. -/
inductive Path (bank : List (Row A)) (v : A → Bool) : Nat → Word A → Nat → Prop
  | stop (pc) : Path bank v pc [] pc
  | more {i a y n w q} (hit : bank[i]? = some ⟨a,y,n⟩)
      (tail : Path bank v (branch (v a) y n) w q) :
      Path bank v (i + 2) ((a,v a) :: w) q

theorem Path.append {bank : List (Row A)} {v : A → Bool} {i j k a b}
    (l : Path bank v i a j) (r : Path bank v j b k) : Path bank v i (a ++ b) k := by
  induction l with
  | stop => exact r
  | more h _ ih => exact .more h (ih r)

/-- No validity assumption about neighbouring code or continuation labels. -/
theorem wired (v : A → Bool) (g : Guard A) (pre post : List (Row A)) (y n : Nat) :
    Path (pre ++ emit g (pre.length + 2) y n ++ post) v (pre.length + 2)
      (direct v g).2 (branch (direct v g).1 y n) := by
  induction g generalizing pre post y n with
  | test a =>
    apply Path.more (a := a) (y := y) (n := n)
    · simp [emit, List.append_assoc]
    · exact .stop _
  | both g h left right =>
    have l := left pre (emit h (pre.length + 2 + width g) y n ++ post)
      (pre.length + 2 + width g) n
    have r := right (pre ++ emit g (pre.length + 2) (pre.length + 2 + width g) n) post y n
    simp only [List.length_append, rows, show pre.length + width g + 2 =
      pre.length + 2 + width g by omega, List.append_assoc] at r
    cases e : (direct v g).1 <;> simp [e, emit, direct, branch, List.append_assoc] at l ⊢
    · exact l
    · exact l.append r
  | either g h left right =>
    have l := left pre (emit h (pre.length + 2 + width g) y n ++ post)
      y (pre.length + 2 + width g)
    have r := right (pre ++ emit g (pre.length + 2) y (pre.length + 2 + width g)) post y n
    simp only [List.length_append, rows, show pre.length + width g + 2 =
      pre.length + 2 + width g by omega, List.append_assoc] at r
    cases e : (direct v g).1 <;> simp [e, emit, direct, branch, List.append_assoc] at l ⊢
    · exact l.append r
    · exact l

/-- Fuel bounds the interpreter used to observe the target. It is not
a field in the generated rows or in the host's packet. -/
def drive (bank : List (Row A)) (v : A → Bool) : Nat → Nat → Option (Bool × Word A)
  | 0, _ => some (false, [])
  | 1, _ => some (true, [])
  | _ + 2, 0 => none
  | i + 2, k + 1 =>
    match bank[i]? with
    | none => none
    | some row =>
      let b := v row.probe
      (drive bank v (branch b row.yes row.no) k).map
        (fun r => (r.1, (row.probe,b) :: r.2))

theorem Path.run {bank : List (Row A)} {v : A → Bool} {pc w q} (p : Path bank v pc w q)
    {b : Bool} (done : q = branch b 1 0) (fuel) :
    drive bank v pc fuel = if w.length ≤ fuel then some (b,w) else none := by
  induction p generalizing fuel with
  | stop =>
    subst_vars
    cases b <;> simp [branch,drive]
  | more h _ ih =>
    cases fuel with
    | zero => simp [drive]
    | succ k =>
      rw [drive,h]
      simp only [ih done k,List.length_cons,Nat.succ_le_succ_iff]
      split <;> rfl

theorem bound (v : A → Bool) (g : Guard A) : (direct v g).2.length ≤ width g := by
  induction g with
  | test => exact Nat.le_refl _
  | both g h l r | either g h l r =>
    cases e : (direct v g).1 <;> simp [direct, width, e] <;> omega

/-- Both the exact trace and the smallest sufficient fuel are observable.
The target has one program counter and no return stack. -/
theorem compiled (v : A → Bool) (g : Guard A) (fuel : Nat) :
    drive (emit g 2 1 0) v 2 fuel =
      if (direct v g).2.length ≤ fuel then some (direct v g) else none := by
  simpa using (wired v g [] [] 1 0).run (b := (direct v g).1) rfl fuel

theorem ready (v : A → Bool) (g : Guard A) :
    (∃ w, drive (emit g 2 1 0) v 2 (width g) = some (true,w)) ↔ accepts v g := by
  rw [compiled, ite_eq_left (bound v g), ← decision]
  cases direct v g
  simp

variable {I : Type}

/-- A nonempty basis of sufficient bundles. A probe tests availability
of a whole bundle, as with a word mask. Empty bundles are allowed. -/
def alternativesOf (a : A) : List A → Guard A
  | [] => .test a
  | b :: rest => .either (.test a) (alternativesOf b rest)

theorem accepts_alternative (v : A → Bool) (a : A) (as : List A) :
    accepts v (alternativesOf a as) ↔ ∃ b ∈ a :: as, v b = true := by
  induction as generalizing a with
  | nil => simp [alternativesOf, accepts]
  | cons b rest ih =>
    rw [alternativesOf, accepts, ih]
    simp only [accepts, List.mem_cons, exists_eq_or_imp]

/-- The offer universe may be infinite. Only the supplied basis is
finite. Sound rows and coverage are separate compiler obligations. -/
theorem basis {r : Demand I} (u : Up r) (a : A) (as : List A) (packet : A → Offer I)
    (valid : ∀ b ∈ a :: as, r (packet b))
    (total : ∀ x, r x → ∃ b ∈ a :: as, Below (packet b) x)
    (x : Offer I) (probe : A → Bool) (exactTest : ∀ b, probe b = true ↔ Below (packet b) x) :
    (∃ w, drive (emit (alternativesOf a as) 2 1 0) probe 2
      (width (alternativesOf a as)) = some (true,w)) ↔ r x := by
  rw [ready, accepts_alternative]
  constructor
  · exact fun ⟨b,h,t⟩ => u ((exactTest b).mp t) (valid b h)
  · intro ok
    obtain ⟨b,h,t⟩ := total x ok
    exact ⟨b,h,(exactTest b).mpr t⟩

end Koto.Repair
