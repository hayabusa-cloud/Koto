import Proof.CausalChoice

namespace Koto.Lifetime.Causal.Example

/-- Two terminals and a receipt which can be published only after both. -/
inductive Lane where
  | left | right | receipt
  deriving DecidableEq, Repr

open Lane

def roster : List Lane := [left, right, receipt]
def edges : List (Dependency Lane) := [⟨⟨receipt,0⟩,⟨left,0⟩⟩, ⟨⟨receipt,0⟩,⟨right,0⟩⟩]
def rows : List (Lane × Nat) := [(left,1), (right,1)]
def limit : Counts Lane := fun _ => 1
def early : Counts Lane | receipt => 0 | _ => 1
def late : Counts Lane := limit

private theorem early_valid : Valid edges limit early := by
  constructor
  · intro b
    cases b <;> decide
  · intro d mem
    simp [edges] at mem
    rcases mem with rfl | rfl <;> decide

private theorem late_valid : Valid edges limit late := by
  constructor
  · exact fun _ => Nat.le_refl _
  · intro d mem
    simp [edges] at mem
    rcases mem with rfl | rfl <;> decide

theorem minimum_before_and_after_receipt :
    minimumProbes edges (some rows) early roster = some [left, right] ∧
    minimumProbes edges (some rows) late roster = some [receipt] := by decide

/-- A first query is shared by all inputs. Exact pointwise optimality is
impossible on this fixed, acyclic three-event graph. -/
theorem no_uniform_optimum (test : CounterTest Lane)
    (correct : ∀ y, Valid edges limit y → test.eval y = releaseReady (some rows) y) :
    ¬ ((test.reads early).length ≤ 2 ∧ (test.reads late).length ≤ 1) := by
  rintro ⟨earlyBound, lateBound⟩
  have ep : test.eval early = true := (correct _ early_valid).trans (by decide)
  have lp : test.eval late = true := (correct _ late_valid).trans (by decide)
  have cov := (evidence_covers edges early (test.reads early) rows).1
    (adaptive_reads_certify early_valid _ test correct ep)
  have needed (b : Lane) (side : b = left ∨ b = right) : b ∈ test.reads early := by
    have row : (b,1) ∈ rows := by rcases side with rfl | rfl <;> decide
    obtain ⟨i, mem, reaches⟩ := cov b 1 row (by decide)
    have unique : ∀ i, 1 ≤ stamp edges i (early i) b → i = b := by
      rcases side with rfl | rfl <;> intro i <;> cases i <;> decide
    exact unique i reaches ▸ mem
  have lc := adaptive_reads_certify late_valid _ test correct lp
  cases test with
  | answer value => exact List.not_mem_nil (needed left (Or.inl rfl))
  | read i next =>
    change ((_ :: (next (late i)).reads late) : List Lane).length ≤ 1 at lateBound
    have noMore : (next (late i)).reads late = [] := by simpa using lateBound
    change releaseReady (some rows) (evidence edges late (i :: (next (late i)).reads late)) = true at lc
    rw [noMore] at lc
    have first : i = receipt := by
      cases i with
      | left => exact False.elim ((by decide : releaseReady (some rows) (evidence edges late [left]) ≠ true) lc)
      | right => exact False.elim ((by decide : releaseReady (some rows) (evidence edges late [right]) ≠ true) lc)
      | receipt => rfl
    subst i
    have subset : roster ⊆ (CounterTest.read receipt next).reads early := by
      intro b member
      cases b with
      | left => exact needed left (Or.inl rfl)
      | right => exact needed right (Or.inr rfl)
      | receipt => exact List.mem_cons_self
    have size := (by decide : roster.Nodup).length_le_of_subset subset
    have impossible := Nat.le_trans size earlyBound
    exact (by decide : ¬ roster.length ≤ 2) impossible

end Koto.Lifetime.Causal.Example
