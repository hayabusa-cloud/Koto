import Proof.CausalRelease

/-! Recover the possible prefix observations of an executable finite dependency graph. -/

namespace Koto.Lifetime.Causal

variable {Lane : Type u} [DecidableEq Lane]

def nextCount (x : Counts Lane) (b : Lane) : Counts Lane :=
  fun i => if i = b then x i + 1 else x i

/-- Strict predecessors must already have happened before this local event. -/
def Enabled (edges : List (Dependency Lane)) (x : Counts Lane) (b : Lane) : Prop :=
  ∀ d ∈ edges, d.event.lane = b → d.event.index = x b → d.requires.index < x d.requires.lane

inductive Schedulable (edges : List (Dependency Lane)) : Counts Lane → Counts Lane → Prop where
  | done {x} : Schedulable edges x x
  | step {x y} (b : Lane) : Enabled edges x b → Schedulable edges (nextCount x b) y →
      Schedulable edges x y

private theorem grows_next (x : Counts Lane) (b : Lane) : Below x (nextCount x b) := by
  intro i
  by_cases eq : i = b <;> simp [nextCount, eq]

private theorem consistent_next {edges : List (Dependency Lane)} {x : Counts Lane} {b : Lane}
    (ok : Consistent edges x) (canStep : Enabled edges x b) : Consistent edges (nextCount x b) := by
  intro d mem seen
  apply Nat.lt_of_lt_of_le _ (grows_next x b _)
  by_cases was : d.event.index < x d.event.lane
  · exact ok d mem was
  · by_cases side : d.event.lane = b
    · apply canStep d mem side
      simp [nextCount, side] at seen was
      omega
    · simp [nextCount, side] at seen
      exact (was seen).elim

private theorem Schedulable.bounds {edges : List (Dependency Lane)} {x y : Counts Lane}
    (run : Schedulable edges x y) : Below x y ∧ (Consistent edges x → Consistent edges y) := by
  induction run with
  | done => exact ⟨fun _ => Nat.le_refl _, id⟩
  | step b enabled _ ih =>
    exact ⟨fun i => Nat.le_trans (grows_next _ b i) (ih.1 i), fun ok => ih.2 (consistent_next ok enabled)⟩

private def capAt (cut x : Counts Lane) : Counts Lane := fun i => min (cut i) (x i)
private def startAt (cut x : Counts Lane) : Counts Lane := fun i => max (cut i) (x i)

private theorem cap_next (x cut : Counts Lane) (b : Lane) :
    capAt cut (nextCount x b) =
      if x b < cut b then nextCount (capAt cut x) b else capAt cut x := by
  funext i
  by_cases take : x b < cut b <;> by_cases eq : i = b <;>
    simp [capAt, nextCount, take, eq] <;> omega

private theorem start_next (x cut : Counts Lane) (b : Lane) :
    startAt cut (nextCount x b) =
      if x b < cut b then startAt cut x else nextCount (startAt cut x) b := by
  funext i
  by_cases take : x b < cut b <;> by_cases eq : i = b <;>
    simp [startAt, nextCount, take, eq] <;> omega

private theorem factor {edges : List (Dependency Lane)} {x y : Counts Lane}
    (run : Schedulable edges x y) (cut : Counts Lane) (closed : Consistent edges cut) :
    Schedulable edges (capAt cut x) (capAt cut y) ∧
      Schedulable edges (startAt cut x) (startAt cut y) := by
  induction run with
  | done => exact ⟨.done, .done⟩
  | @step x y b ready _ ih =>
    obtain ⟨prefixRun, suffixRun⟩ := ih
    rw [cap_next] at prefixRun
    rw [start_next] at suffixRun
    by_cases before : x b < cut b
    · simp [before] at prefixRun suffixRun
      refine ⟨.step b ?_ prefixRun, suffixRun⟩
      intro d member side level
      have dx : d.event.index = x b := by simpa [capAt, Nat.min_eq_right (Nat.le_of_lt before)] using level
      have past := ready d member side dx
      have inCut := closed d member (by simpa [side, dx] using before)
      change _ < min _ _
      omega
    · simp [before] at prefixRun suffixRun
      refine ⟨prefixRun, .step b ?_ suffixRun⟩
      intro d member side level
      have dx : d.event.index = x b := by simpa [startAt, Nat.max_eq_right (by omega : cut b ≤ x b)] using level
      exact Nat.lt_of_lt_of_le (ready d member side dx) (Nat.le_max_right _ _)

/-- One complete run witnesses feasibility. Exactly the bounded consistent
cuts can occur between the beginning and end of a run of the same graph. -/
theorem valid_iff_schedulable {edges : List (Dependency Lane)} {limit : Counts Lane}
    (complete : Schedulable edges (fun _ => 0) limit) (cut : Counts Lane) :
    Valid edges limit cut ↔
      Schedulable edges (fun _ => 0) cut ∧ Schedulable edges cut limit := by
  constructor
  · rintro ⟨bounded, closed⟩
    obtain ⟨prefixRun, suffixRun⟩ := factor complete cut closed
    have a : capAt cut (fun _ => 0) = (fun _ => 0) := by funext i; simp [capAt]
    have b : capAt cut limit = cut := by funext i; exact Nat.min_eq_left (bounded i)
    have c : startAt cut (fun _ => 0) = cut := by funext i; simp [startAt]
    have d : startAt cut limit = limit := by funext i; exact Nat.max_eq_right (bounded i)
    rw [a, b] at prefixRun
    rw [c, d] at suffixRun
    exact ⟨prefixRun, suffixRun⟩
  · rintro ⟨toCut, fromCut⟩
    exact ⟨fromCut.bounds.1, toCut.bounds.2 (by simp [Consistent])⟩

/-- Competitors need to answer correctly only on prefixes of complete runs. -/
theorem attainable_schedulable_iff {edges : List (Dependency Lane)} {limit x : Counts Lane}
    (complete : Schedulable edges (fun _ => 0) limit) (valid : Valid edges limit x)
    (table : Option (List (Lane × Nat))) (probes : List Lane) :
    (∃ test : CounterTest Lane,
      (∀ y, Schedulable edges (fun _ => 0) y → Schedulable edges y limit →
        test.eval y = releaseReady table y) ∧ test.eval x = true ∧ test.reads x = probes) ↔
      releaseReady table (evidence edges x probes) = true := by
  rw [← attainable_reads_iff valid table probes]
  constructor
  · rintro ⟨t, correct, pass, trace⟩
    exact ⟨t, fun y ok => let ⟨a,b⟩ := (valid_iff_schedulable complete y).1 ok; correct y a b, pass, trace⟩
  · rintro ⟨t, correct, pass, trace⟩
    exact ⟨t, fun y a b => correct y ((valid_iff_schedulable complete y).2 ⟨a,b⟩), pass, trace⟩

end Koto.Lifetime.Causal
