import Proof.ReleaseCuts

/-! Compile a release against separately supplied local words. A successful
table contains only positive foreign prefix bounds. The online test takes
prefix counters as input and never consults a request key or a loan list. -/

namespace Koto.Lifetime

open Sequence (Resource)

variable {Lane : Type u} [DecidableEq Lane]

def compileRelease (loans : Loans) (o : Owners Lane) (scripts : Lane → List Event)
    (r : Resource) : List Lane → Option (List (Lane × Nat))
  | [] => some []
  | b :: rest => do
    let rows ← compileRelease loans o scripts r rest
    if b = o.retirement r then return rows
    match releaseCut loans r (scripts b) with
    | none => none
    | some 0 => return rows
    | some (n + 1) => return (b, n + 1) :: rows

def releaseReady (table : Option (List (Lane × Nat))) (counts : Lane → Nat) : Bool :=
  match table with
  | none => false
  | some rows => rows.all fun (b, n) => decide (n ≤ counts b)

omit [DecidableEq Lane] in
theorem releaseReady_rows (rows : List (Lane × Nat)) (counts : Lane → Nat) :
    releaseReady (some rows) counts = true ↔ ∀ b n, (b,n) ∈ rows → n ≤ counts b := by
  simp only [releaseReady, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro ok b n row
    exact ok (b,n) row
  · intro ok ⟨b,n⟩ row
    exact ok b n row

/-- Every roster entry contributes exactly its foreign lower-bound test. -/
theorem compileRelease_spec (loans : Loans) (o : Owners Lane) (scripts : Lane → List Event)
    (r : Resource) (roster : List Lane) (counts : Lane → Nat) :
    releaseReady (compileRelease loans o scripts r roster) counts = true ↔
      ∀ b ∈ roster, b ≠ o.retirement r → Reached (releaseCut loans r (scripts b)) (counts b) := by
  induction roster with
  | nil => simp [compileRelease, releaseReady]
  | cons b rest ih =>
    have split : (∀ x ∈ b :: rest, x ≠ o.retirement r →
          Reached (releaseCut loans r (scripts x)) (counts x)) ↔
        (b ≠ o.retirement r → Reached (releaseCut loans r (scripts b)) (counts b)) ∧
          releaseReady (compileRelease loans o scripts r rest) counts = true := by
      rw [ih]
      simp
    rw [split]
    cases tail : compileRelease loans o scripts r rest with
    | none => simp [compileRelease, tail, releaseReady]
    | some rows =>
      by_cases owner : b = o.retirement r
      · simp [compileRelease, tail, owner]
      · cases cut : releaseCut loans r (scripts b) with
        | none => simp [compileRelease, tail, owner, cut, releaseReady, Reached]
        | some n =>
          cases n <;> simp [compileRelease, tail, owner, cut, releaseReady, Reached]

/-- The emitted rows are exactly the positive bounds, in roster order.
In particular, a unique roster emits at most one row per foreign lane. -/
theorem compileRelease_rows {loans : Loans} {o : Owners Lane} {scripts : Lane → List Event}
    {r roster rows} (compiled : compileRelease loans o scripts r roster = some rows) :
    rows = roster.filterMap (fun b =>
      if b = o.retirement r then none else
      match releaseCut loans r (scripts b) with
      | some (n + 1) => some (b, n + 1)
      | _ => none) := by
  induction roster generalizing rows with
  | nil => simpa [compileRelease] using compiled.symm
  | cons b rest ih =>
    cases tail : compileRelease loans o scripts r rest with
    | none => simp [compileRelease, tail] at compiled
    | some tailRows =>
      have correct := ih tail
      by_cases owner : b = o.retirement r
      · simpa [compileRelease, tail, owner, correct] using compiled.symm
      · cases cut : releaseCut loans r (scripts b) with
        | none => simp [compileRelease, tail, owner, cut] at compiled
        | some n =>
          cases n <;> simpa [compileRelease, tail, owner, cut, correct] using compiled.symm

theorem compileRelease_none_iff (loans : Loans) (o : Owners Lane) (scripts : Lane → List Event)
    (r : Resource) (roster : List Lane) :
    compileRelease loans o scripts r roster = none ↔
      ∃ b ∈ roster, b ≠ o.retirement r ∧ releaseCut loans r (scripts b) = none := by
  induction roster with
  | nil => simp [compileRelease]
  | cons b rest ih =>
    have split : (∃ x ∈ b :: rest, x ≠ o.retirement r ∧ releaseCut loans r (scripts x) = none) ↔
        (b ≠ o.retirement r ∧ releaseCut loans r (scripts b) = none) ∨
        compileRelease loans o scripts r rest = none := by
      rw [ih]
      simp only [List.mem_cons]
      grind
    rw [split]
    cases tail : compileRelease loans o scripts r rest with
    | none => simp [compileRelease, tail]
    | some rows =>
      by_cases owner : b = o.retirement r
      · simp [compileRelease, tail, owner]
      · cases cut : releaseCut loans r (scripts b) with
        | none => simp [compileRelease, tail, owner, cut]
        | some n => cases n <;> simp [compileRelease, tail, owner, cut]

/-- The lane lengths form a passing upper bound for the independent counter domain. -/
theorem compiled_full_counts {loans : Loans} {o : Owners Lane} {scripts : Lane → List Event}
    {r roster rows} (compiled : compileRelease loans o scripts r roster = some rows) :
    releaseReady (some rows) (fun b => (scripts b).length) = true := by
  rw [← compiled, compileRelease_spec]
  intro b member foreign
  apply (releaseCut_spec _ _ _ _).2
  simp only [List.take_length]
  intro q admitted loan
  apply Classical.byContradiction
  intro missing
  have absent := (releaseCut_none_iff loans r (scripts b)).2 ⟨q, admitted, loan, missing⟩
  have impossible := (compileRelease_none_iff loans o scripts r roster).2 ⟨b, member, foreign, absent⟩
  simp [compiled] at impossible

/-- The executable table replaces all loan-dependent ordering tests in a complete
interleaving of the supplied scripts. The roster covers every event in the schedule. -/
theorem accepted_iff_compiled {loans : Loans} {o : Owners Lane} {word : List Event}
    (scripts : Lane → List Event) (roster : List Lane)
    (projected : ∀ b, o.project b word = scripts b)
    (covered : ∀ e ∈ word, o.role e ∈ roster) (checked : ∀ b, Accepted loans (scripts b)) :
    Accepted loans word ↔ ∀ past r rest, word = past ++ .release r :: rest →
      releaseReady (compileRelease loans o scripts r roster)
        (fun b => (o.project b past).length) = true := by
  rw [accepted_iff_foreignCuts loans o word (fun b => projected b ▸ checked b)]
  constructor
  · intro cuts past r rest pos
    apply (compileRelease_spec _ _ _ _ _ _).2
    intro b _ foreign
    rw [← projected]
    exact cuts past r rest pos b foreign
  · intro tables past r rest pos b foreign
    by_cases known : b ∈ roster
    · rw [projected]
      exact (compileRelease_spec _ _ _ _ _ _).1 (tables past r rest pos) b known foreign
    · have empty : o.project b word = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e present
        obtain ⟨member, side⟩ := List.mem_filter.mp present
        exact known (by simpa [of_decide_eq_true side] using covered e member)
      apply (releaseCut_spec _ _ _ _).2
      simp [empty]

/-- On independently supplied prefix counts bounded by a passing vector, an
exact test must observe every lane with a positive row. This measures data
dependence and holds even for comparators different from `releaseReady`. -/
theorem least_counter_support (rows : List (Lane × Nat)) (top : Lane → Nat)
    (passes : releaseReady (some rows) top = true) (observes : Lane → Prop) :
    (∀ x y : Lane → Nat, (∀ b, x b ≤ top b) → (∀ b, y b ≤ top b) →
      (∀ b, observes b → x b = y b) →
      releaseReady (some rows) x = releaseReady (some rows) y) ↔
      ∀ b n, (b,n) ∈ rows → 0 < n → observes b := by
  constructor
  · intro sufficient b n row pos
    apply Classical.byContradiction
    intro blind
    let low (a : Lane) := if a = b then 0 else top a
    have bounded : ∀ a, low a ≤ top a := by intro a; simp [low]; split <;> omega
    have same : ∀ a, observes a → top a = low a := by
      intro a obs
      have different : a ≠ b := fun eq => blind (eq ▸ obs)
      simp [low, different]
    have eq := sufficient top low (fun a => Nat.le_refl _) bounded same
    have all := (releaseReady_rows rows low).1 (eq ▸ passes) b n row
    simp [low] at all
    omega
  · intro required x y _ _ same
    apply Bool.eq_iff_iff.mpr
    rw [releaseReady_rows, releaseReady_rows]
    constructor
    · intro pass b n row
      cases n with
      | zero => exact Nat.zero_le _
      | succ n => rw [← same b (required b _ row (Nat.zero_lt_succ n))]; exact pass b _ row
    · intro pass b n row
      cases n with
      | zero => exact Nat.zero_le _
      | succ n => rw [same b (required b _ row (Nat.zero_lt_succ n))]; exact pass b _ row

private def remainingRow (seen : Lane → Nat) (row : Lane × Nat) : Option (Lane × Nat) :=
  let (b, n) := row
  if n ≤ seen b then none else some (b, n - seen b)

/-- Transfer the outstanding counts for the same scripts after a certified prefix. -/
def remainingRelease (table : Option (List (Lane × Nat))) (seen : Lane → Nat) :=
  table.map (List.filterMap (remainingRow seen))

omit [DecidableEq Lane] in
theorem releaseReady_remaining (table : Option (List (Lane × Nat))) (seen delta : Lane → Nat) :
    releaseReady (remainingRelease table seen) delta =
      releaseReady table (fun b => seen b + delta b) := by
  cases table with
  | none => rfl
  | some rows =>
    simp only [releaseReady, remainingRelease, Option.map_some]
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨b,n⟩ := row
      by_cases done : n ≤ seen b
      · have enough : n ≤ seen b + delta b := by omega
        simp [remainingRow, done, enough, ih]
      · have smaller : n - seen b ≤ delta b ↔ n ≤ seen b + delta b := by omega
        simp [remainingRow, done, smaller, ih]

omit [DecidableEq Lane] in
theorem remainingRelease_add (table : Option (List (Lane × Nat))) (a b : Lane → Nat) :
    remainingRelease (remainingRelease table a) b =
      remainingRelease table (fun i => a i + b i) := by
  cases table with
  | none => rfl
  | some rows =>
    simp only [remainingRelease, Option.map_some, Option.some.injEq]
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨i,n⟩ := row
      by_cases first : n ≤ a i
      · have both : n ≤ a i + b i := by omega
        simp [remainingRow, first, both, ih]
      · by_cases second : n - a i ≤ b i
        · have both : n ≤ a i + b i := by omega
          simp [remainingRow, first, second, both, ih]
        · have both : ¬ n ≤ a i + b i := by omega
          simp [remainingRow, first, second, both, ih, Nat.sub_sub]

end Koto.Lifetime
