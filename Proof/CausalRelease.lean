import Proof.CausalCut
import Proof.ReleaseCost

/-! Exact certificates for a passing release on a consistent cut. -/

namespace Koto.Lifetime.Causal

open Sequence (Resource)

variable {Lane : Type u} [DecidableEq Lane]

omit [DecidableEq Lane] in
private theorem ready_mono {table : Option (List (Lane × Nat))} {x y : Counts Lane}
    (smaller : Below x y) (pass : releaseReady table x = true) : releaseReady table y = true := by
  cases table with
  | none => simp [releaseReady] at pass
  | some rows =>
    exact (releaseReady_rows rows y).2 (fun b n mem =>
      Nat.le_trans ((releaseReady_rows rows x).1 pass b n mem) (smaller b))

/-- The least completion is a counterexample whenever the observed lanes
do not certify the release. All completions agree on the actual counter values. -/
theorem certificate_iff {edges : List (Dependency Lane)} {limit x : Counts Lane}
    (valid : Valid edges limit x) (table : Option (List (Lane × Nat))) (probes : List Lane) :
    releaseReady table (evidence edges x probes) = true ↔
      ∀ y, Valid edges limit y → (∀ b ∈ probes, y b = x b) → releaseReady table y = true := by
  constructor
  · intro pass y ok same
    exact ready_mono (evidence_least ok.2 probes (fun b seen => Nat.le_of_eq (same b seen).symm)) pass
  · intro all
    have below := evidence_least valid.2 probes (fun _ _ => Nat.le_refl _)
    exact all _ ⟨fun b => Nat.le_trans (below b) (valid.1 b), evidence_consistent _ _ _⟩
      (evidence_agrees valid.2 probes)

/-- On its successful path the fast check reads the chosen lanes. A missed
threshold delegates to the original exact table. -/
private def tryProbes (expected : Counts Lane) (fallback : CounterTest Lane) :
    List Lane → CounterTest Lane
  | [] => .answer true
  | b :: bs => .read b (fun n => if expected b ≤ n then tryProbes expected fallback bs else fallback)

omit [DecidableEq Lane] in
private theorem tryProbes_eval (expected : Counts Lane) (fallback : CounterTest Lane)
    (probes : List Lane) (y : Counts Lane) :
    (tryProbes expected fallback probes).eval y =
      (probes.all (fun b => decide (expected b ≤ y b)) || fallback.eval y) := by
  induction probes with
  | nil => simp [tryProbes, CounterTest.eval]
  | cons b bs ih =>
    by_cases ok : expected b ≤ y b <;> simp [tryProbes, CounterTest.eval, ok, ih]

omit [DecidableEq Lane] in
private theorem tryProbes_reads (x : Counts Lane) (fallback : CounterTest Lane) (bs : List Lane) :
    (tryProbes x fallback bs).reads x = bs := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [tryProbes, CounterTest.reads, ih]

/-- Validate a proposed profile and probe list at construction. A fast-path
miss runs the direct table, which can still authorize the release. -/
def compileCheck (edges : List (Dependency Lane)) (table : Option (List (Lane × Nat)))
    (profile : Counts Lane) (probes : List Lane) : CounterTest Lane :=
  match table with
  | none => .answer false
  | some rows =>
    if releaseReady (some rows) (evidence edges profile probes) then
      tryProbes profile (tableTest rows) probes
    else tableTest rows

theorem compileCheck_correct {edges : List (Dependency Lane)} {y : Counts Lane}
    (ok : Consistent edges y) (table : Option (List (Lane × Nat)))
    (profile : Counts Lane) (probes : List Lane) :
    (compileCheck edges table profile probes).eval y = releaseReady table y := by
  cases table with
  | none => rfl
  | some rows =>
    by_cases cert : releaseReady (some rows) (evidence edges profile probes) = true
    · simp only [compileCheck, cert, ↓reduceIte, tryProbes_eval, tableTest_correct]
      cases hits : probes.all (fun b => decide (profile b ≤ y b)) with
      | false => rfl
      | true =>
        have observed : ∀ b ∈ probes, profile b ≤ y b := by simpa using hits
        rw [ready_mono (evidence_least ok probes observed) cert]
        rfl
    · simpa [compileCheck, cert] using tableTest_correct rows y

theorem compileCheck_reads {edges : List (Dependency Lane)} {x : Counts Lane}
    {table : Option (List (Lane × Nat))} {probes : List Lane}
    (cert : releaseReady table (evidence edges x probes) = true) :
    (compileCheck edges table x probes).reads x = probes := by
  cases table with
  | none => simp [releaseReady] at cert
  | some rows => simpa [compileCheck, cert] using tryProbes_reads x (tableTest rows) probes

private theorem installed_eval {old : List (Dependency Lane)} {rows : List (Lane × Nat)}
    {profile : Counts Lane} {probes : List Lane}
    (installed : releaseReady (some rows) (evidence old profile probes) = true) (y : Counts Lane) :
    (compileCheck old (some rows) profile probes).eval y =
      (probes.all (fun b => decide (profile b ≤ y b)) || releaseReady (some rows) y) := by
  simp [compileCheck, installed, tryProbes_eval, tableTest_correct]

/-- Reuse the already compiled fast path after a change of prerequisites.
If the least cut at which its guard can fire exceeds the new limits, the guard
is unreachable. Otherwise correctness is precisely readiness at that cut. -/
theorem reuse_iff {old : List (Dependency Lane)} {rows : List (Lane × Nat)}
    {profile : Counts Lane} {probes : List Lane}
    (installed : releaseReady (some rows) (evidence old profile probes) = true)
    (newEdges : List (Dependency Lane)) (limit : Counts Lane) :
    (∀ y, Valid newEdges limit y →
      (compileCheck old (some rows) profile probes).eval y = releaseReady (some rows) y) ↔
      (Below (evidence newEdges profile probes) limit →
        releaseReady (some rows) (evidence newEdges profile probes) = true) := by
  constructor
  · intro all fits
    let least := evidence newEdges profile probes
    have exactAt := all least ⟨fits, evidence_consistent _ _ _⟩
    have guard : probes.all (fun b => decide (profile b ≤ least b)) = true := by
      simpa using evidence_contains newEdges profile probes
    rw [installed_eval installed, guard, Bool.true_or] at exactAt
    exact exactAt.symm
  · intro safe y ok
    rw [installed_eval installed]
    cases guard : probes.all (fun b => decide (profile b ≤ y b)) with
    | false => rfl
    | true =>
      have seen : ∀ b ∈ probes, profile b ≤ y b := by simpa using guard
      have below := evidence_least ok.2 probes seen
      rw [ready_mono below (safe (fun b => Nat.le_trans (below b) (ok.1 b)))]
      rfl

/-- A failed revalidation gives the least false authorization. Every valid
cut at which this installed checker authorizes a blocked release is above it. -/
theorem least_stale_authorization {old newEdges : List (Dependency Lane)} {rows : List (Lane × Nat)}
    {profile limit : Counts Lane} {probes : List Lane}
    (installed : releaseReady (some rows) (evidence old profile probes) = true)
    (fits : Below (evidence newEdges profile probes) limit)
    (blocked : releaseReady (some rows) (evidence newEdges profile probes) = false) :
    let least := evidence newEdges profile probes
    let check := compileCheck old (some rows) profile probes
    Valid newEdges limit least ∧ check.eval least = true ∧ releaseReady (some rows) least = false ∧
      ∀ y, Valid newEdges limit y → check.eval y = true → releaseReady (some rows) y = false →
        Below least y := by
  refine ⟨⟨fits, evidence_consistent _ _ _⟩, ?_, blocked, ?_⟩
  · rw [installed_eval installed]
    have guard : probes.all (fun b => decide (profile b ≤ evidence newEdges profile probes b)) = true := by
      simpa using evidence_contains newEdges profile probes
    rw [guard, Bool.true_or]
  · intro y ok passes rejects
    rw [installed_eval installed, rejects, Bool.or_false] at passes
    exact evidence_least ok.2 probes (by simpa using passes)

theorem adaptive_reads_certify {edges : List (Dependency Lane)} {limit x : Counts Lane}
    (valid : Valid edges limit x) (table : Option (List (Lane × Nat)))
    (test : CounterTest Lane) (correct : ∀ y, Valid edges limit y → test.eval y = releaseReady table y)
    (pass : test.eval x = true) :
    releaseReady table (evidence edges x (test.reads x)) = true := by
  apply (certificate_iff valid table (test.reads x)).2
  intro y ok same
  rw [← correct y ok, ← test.agree x y (fun b seen => (same b seen).symm), pass]

/-- Exact list of possible successful transcripts. Choosing a shortest cover
therefore gives the per-input minimum among all correct adaptive checkers. -/
theorem attainable_reads_iff {edges : List (Dependency Lane)} {limit x : Counts Lane}
    (valid : Valid edges limit x) (table : Option (List (Lane × Nat))) (probes : List Lane) :
    (∃ test : CounterTest Lane, (∀ y, Valid edges limit y → test.eval y = releaseReady table y) ∧
      test.eval x = true ∧ test.reads x = probes) ↔
      releaseReady table (evidence edges x probes) = true := by
  constructor
  · rintro ⟨test, correct, pass, trace⟩
    exact trace ▸ adaptive_reads_certify valid table test correct pass
  · intro cert
    refine ⟨compileCheck edges table x probes, fun y ok => compileCheck_correct ok.2 _ _ _,
      ?_, compileCheck_reads cert⟩
    rw [compileCheck_correct valid.2]
    exact ready_mono (evidence_least valid.2 probes (fun _ _ => Nat.le_refl _)) cert

/-- Connect the optimized observer to the original executable lifetime ledger.
Only the counts strictly before each release may be used. -/
theorem accepted_iff_causal_checks {loans : Loans} {o : Owners Lane} {word : List Event}
    (scripts : Lane → List Event) (roster : List Lane)
    (projected : ∀ b, o.project b word = scripts b)
    (covered : ∀ e ∈ word, o.role e ∈ roster) (checked : ∀ b, Accepted loans (scripts b))
    (edges : List (Dependency Lane)) (profile : Resource → Counts Lane)
    (probes : Resource → List Lane)
    (legal : ∀ past r rest, word = past ++ .release r :: rest →
      Consistent edges (fun b => (o.project b past).length)) :
    Accepted loans word ↔ ∀ past r rest, word = past ++ .release r :: rest →
      (compileCheck edges (compileRelease loans o scripts r roster) (profile r) (probes r)).eval
        (fun b => (o.project b past).length) = true := by
  rw [accepted_iff_compiled scripts roster projected covered checked]
  constructor <;> intro h past r rest split
  · rw [compileCheck_correct (legal past r rest split)]
    exact h past r rest split
  · rw [← compileCheck_correct (legal past r rest split) _ (profile r) (probes r)]
    exact h past r rest split

end Koto.Lifetime.Causal
