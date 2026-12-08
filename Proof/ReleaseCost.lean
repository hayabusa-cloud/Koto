import Proof.ReleasePlan

/-! Deterministic adaptive access to independent lane counters. Each read
observes one counter and may choose its continuation using the returned value. -/

namespace Koto.Lifetime

inductive CounterTest (Lane : Type u) where
  | answer (value : Bool)
  | read (lane : Lane) (next : Nat → CounterTest Lane)

variable {Lane : Type u}

def CounterTest.eval (test : CounterTest Lane) (counts : Lane → Nat) : Bool :=
  match test with
  | .answer b => b
  | .read i next => (next (counts i)).eval counts

def CounterTest.reads (test : CounterTest Lane) (counts : Lane → Nat) : List Lane :=
  match test with
  | .answer _ => []
  | .read i next => i :: (next (counts i)).reads counts

theorem CounterTest.agree (test : CounterTest Lane) (x y : Lane → Nat)
    (same : ∀ b ∈ test.reads x, x b = y b) : test.eval x = test.eval y := by
  induction test with
  | answer => rfl
  | read i next ih =>
    have ix : x i = y i := same i List.mem_cons_self
    simp only [CounterTest.eval, ← ix]
    exact ih (x i) (fun b member => same b (List.mem_cons_of_mem _ member))

/-- The direct comparator stops at its first insufficient count. -/
def tableTest : List (Lane × Nat) → CounterTest Lane
  | [] => .answer true
  | (b,n) :: rest => .read b (fun v => if n ≤ v then tableTest rest else .answer false)

theorem tableTest_correct (rows : List (Lane × Nat)) (counts : Lane → Nat) :
    (tableTest rows).eval counts = releaseReady (some rows) counts := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨b,n⟩ := row
    by_cases ok : n ≤ counts b <;> simp [tableTest, CounterTest.eval, releaseReady, ok] at *
    exact ih

theorem tableTest_passing_reads {rows : List (Lane × Nat)} {counts : Lane → Nat}
    (pass : releaseReady (some rows) counts = true) :
    (tableTest rows).reads counts = rows.map Prod.fst := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨b,n⟩ := row
    have ok := (releaseReady_rows _ _).1 pass b n List.mem_cons_self
    have tail : releaseReady (some rest) counts = true := by simpa [releaseReady, ok] using pass
    simp [tableTest, CounterTest.reads, ok, ih tail]

variable [DecidableEq Lane]

/-- Changing one unseen positive coordinate to zero preserves every observation
along this adaptive path and would reverse the required decision. -/
theorem CounterTest.reads_required (test : CounterTest Lane) (rows : List (Lane × Nat))
    (top : Lane → Nat) (pass : releaseReady (some rows) top = true)
    (correct : ∀ x : Lane → Nat, (∀ b, x b ≤ top b) →
      test.eval x = releaseReady (some rows) x)
    {b n} (row : (b,n) ∈ rows) (positive : 0 < n) : b ∈ test.reads top := by
  apply Classical.byContradiction
  intro blind
  let low (i : Lane) := if i = b then 0 else top i
  have bounded : ∀ i, low i ≤ top i := by intro i; simp [low]; split <;> omega
  have same := test.agree top low (by
    intro i seen
    have different : i ≠ b := fun eq => blind (eq ▸ seen)
    simp [low, different])
  rw [correct top (fun _ => Nat.le_refl _), correct low bounded, pass] at same
  have enough := (releaseReady_rows rows low).1 same.symm b n row
  simp [low] at enough
  omega

private theorem compiled_support {loans : Loans} {o : Owners Lane} {scripts r roster rows}
    (compiled : compileRelease loans o scripts r roster = some rows) :
    (rows.map Prod.fst).Sublist roster ∧ ∀ p ∈ rows, 0 < p.2 := by
  induction roster generalizing rows with
  | nil =>
    simp [compileRelease] at compiled
    subst rows
    simp
  | cons b rest ih =>
    cases tail : compileRelease loans o scripts r rest with
    | none => simp [compileRelease, tail] at compiled
    | some tailRows =>
      obtain ⟨sub, pos⟩ := ih tail
      by_cases owner : b = o.retirement r
      · simp [compileRelease, tail, owner] at compiled
        subst rows
        exact ⟨sub.cons b, pos⟩
      · cases cut : releaseCut loans r (scripts b) with
        | none => simp [compileRelease, tail, owner, cut] at compiled
        | some k =>
          cases k with
          | zero =>
            simp [compileRelease, tail, owner, cut] at compiled
            subst rows
            exact ⟨sub.cons b, pos⟩
          | succ k =>
            simp [compileRelease, tail, owner, cut] at compiled
            subst rows
            refine ⟨sub.cons_cons b, ?_⟩
            intro p member
            rcases List.mem_cons.mp member with rfl | older
            · exact Nat.zero_lt_succ _
            · exact pos p older

/-- For a distinct roster, the table attains the minimum number of counter
reads on *each* passing vector among all exact deterministic adaptive tests. -/
theorem compileRelease_optimal_reads {loans : Loans} {o : Owners Lane} {scripts r roster rows}
    (compiled : compileRelease loans o scripts r roster = some rows) (distinct : roster.Nodup)
    (test : CounterTest Lane) (top : Lane → Nat) (pass : releaseReady (some rows) top = true)
    (correct : ∀ x : Lane → Nat, (∀ b, x b ≤ top b) →
      test.eval x = releaseReady (some rows) x) :
    (tableTest rows).reads top = rows.map Prod.fst ∧
      rows.length ≤ (test.reads top).length := by
  obtain ⟨sub, positive⟩ := compiled_support compiled
  refine ⟨tableTest_passing_reads pass, ?_⟩
  have subset : rows.map Prod.fst ⊆ test.reads top := by
    intro i member
    obtain ⟨⟨b,n⟩, row, rfl⟩ := List.mem_map.mp member
    exact test.reads_required rows top pass correct row (positive (b,n) row)
  simpa using (sub.nodup distinct).length_le_of_subset subset

end Koto.Lifetime
