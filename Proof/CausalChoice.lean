import Proof.CausalRelease

/-! A finite offline selector for an anticipated cut. -/

namespace Koto.Lifetime.Causal

variable {Lane : Type u}

private def choices : List Lane → List (List Lane)
  | [] => [[]]
  | b :: bs =>
    let rest := choices bs
    rest ++ rest.map (b :: ·)

private theorem choices_spec (probes roster : List Lane) :
    probes ∈ choices roster ↔ probes.Sublist roster := by
  induction roster generalizing probes with
  | nil => simp [choices]
  | cons b bs ih =>
    simp only [choices, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    grind

private def shortest (ok : List Lane → Bool) : List (List Lane) → Option (List Lane)
  | [] => none
  | p :: ps =>
    let best := shortest ok ps
    if ok p then
      match best with
      | none => some p
      | some q => if p.length ≤ q.length then some p else some q
    else best

private def Best (ok : List Lane → Bool) (ps : List (List Lane)) : Option (List Lane) → Prop
  | none => ∀ p ∈ ps, ok p = false
  | some q => q ∈ ps ∧ ok q = true ∧ ∀ p ∈ ps, ok p = true → q.length ≤ p.length

private theorem shortest_spec (ok : List Lane → Bool) (ps : List (List Lane)) :
    Best ok ps (shortest ok ps) := by
  induction ps with
  | nil => simp [shortest, Best]
  | cons p ps ih =>
    cases best : shortest ok ps with
    | none =>
      rw [best] at ih
      cases hit : ok p <;> simp [shortest, best, hit, Best] at ih ⊢ <;> grind
    | some q =>
      rw [best] at ih
      cases hit : ok p <;> by_cases shorter : p.length ≤ q.length <;>
        simp [shortest, best, hit, shorter, Best] at ih ⊢ <;> grind

variable [DecidableEq Lane]

/-- Enumerate the finite probe choices offline, retaining a shortest certificate. -/
def minimumProbes (edges : List (Dependency Lane)) (table : Option (List (Lane × Nat)))
    (profile : Counts Lane) (roster : List Lane) : Option (List Lane) :=
  shortest (fun bs => releaseReady table (evidence edges profile bs)) (choices roster)

theorem minimumProbes_spec (edges : List (Dependency Lane)) (table : Option (List (Lane × Nat)))
    (profile : Counts Lane) (roster : List Lane) :
    match minimumProbes edges table profile roster with
    | none => ∀ bs, bs.Sublist roster → releaseReady table (evidence edges profile bs) = false
    | some best => best.Sublist roster ∧ releaseReady table (evidence edges profile best) = true ∧
        ∀ bs, bs.Sublist roster → releaseReady table (evidence edges profile bs) = true →
          best.length ≤ bs.length := by
  let good := fun bs => releaseReady table (evidence edges profile bs)
  have h := shortest_spec good (choices roster)
  change (match shortest good (choices roster) with | none => _ | some _ => _)
  cases found : shortest good (choices roster) <;> rw [found] at h <;>
    simpa [Best, choices_spec, good] using h

/-- The selected test is exact on every consistent cut. On the anticipated
passing cut it attains the minimum over all adaptive tests using the roster,
including tests that query in another order or repeat a lane. -/
theorem minimumProbes_optimal {edges : List (Dependency Lane)} {limit x : Counts Lane}
    {table : Option (List (Lane × Nat))} {roster best : List Lane}
    (valid : Valid edges limit x) (distinct : roster.Nodup)
    (selected : minimumProbes edges table x roster = some best)
    (test : CounterTest Lane)
    (correct : ∀ y, Valid edges limit y → test.eval y = releaseReady table y)
    (allowed : ∀ b ∈ test.reads x, b ∈ roster) :
    (compileCheck edges table x best).reads x = best ∧ best.length ≤ (test.reads x).length := by
  have spec := minimumProbes_spec edges table x roster
  rw [selected] at spec
  obtain ⟨_, cert, minimal⟩ := spec
  refine ⟨compileCheck_reads cert, ?_⟩
  have pass : test.eval x = true := by
    rw [correct x valid]
    exact (certificate_iff valid table best).1 cert x valid (by simp)
  let used := test.reads x
  let ordered := roster.filter (fun b => decide (b ∈ used))
  have sub : ordered.Sublist roster := List.filter_sublist
  have keeps : ∀ b ∈ used, b ∈ ordered := by
    intro b seen
    exact List.mem_filter.mpr ⟨allowed b seen, by simpa using seen⟩
  have cert' : releaseReady table (evidence edges x ordered) = true := by
    apply (certificate_iff valid table ordered).2
    intro y ok same
    exact (certificate_iff valid table used).1 (adaptive_reads_certify valid table test correct pass)
      y ok (fun b seen => same b (keeps b seen))
  apply Nat.le_trans (minimal ordered sub cert')
  apply (sub.nodup distinct).length_le_of_subset
  intro b member
  have inUsed := (List.mem_filter.mp member).2
  simpa using inUsed

end Koto.Lifetime.Causal
