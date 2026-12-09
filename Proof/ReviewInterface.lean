import Proof.ReviewContinuation

/-! Comparing independently authored callbacks for one review receiver. -/

namespace Koto.OpenHandler.Discard.Recursive.ReviewContext
open ReviewDepth
open ResumedClose (Probe)
variable {A Q : Type} [DecidableEq A]

private def below (limit : Option Nat) (n : Nat) : Bool :=
  limit.elim true (fun k => decide (n < k))

/-- The first count the graph cannot expose. A missing bound means every
    count is reachable. A bound of zero includes the case of a silent wait. -/
private def firstMissing [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) : Option Nat :=
  if (findingAt alphabet g p 0).isNone then some 0 else
    match capacity alphabet g p with
    | .finite n => some (n+1)
    | .unbounded => none

private theorem firstMissing_exact [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) (n : Nat) :
    below (firstMissing alphabet g p) n = true ↔ Possible g p n g.initial := by
  classical
  by_cases absent : findingAt alphabet g p 0 = none
  · have no := (findingAt_none alphabet g p 0).mp absent
    have never : ¬Possible g p n g.initial := fun h => no (possible_of_le g p _ (Nat.zero_le n) h)
    simp [firstMissing,absent,below,never]
  · have present : (findingAt alphabet g p 0).isNone = false := by
      cases h : findingAt alphabet g p 0 <;> simp_all
    cases n with
    | zero =>
      have hit : Possible g p 0 g.initial := Classical.byContradiction (fun no => absent ((findingAt_none ..).mpr no))
      cases h : capacity alphabet g p <;> simp [firstMissing,present,h,below,hit]
    | succ n =>
      have exactAt := not_congr (capacity_exact alphabet g p n)
      simp only [Classical.not_not] at exactAt
      apply Iff.trans _ exactAt
      cases h : capacity alphabet g p <;> simp [firstMissing,present,h,below,Capacity.admits]

private def withoutReturns (g : Graph A Q) : Graph A Q := {g with returns := fun _ => false}

private theorem stops_exact (g : Graph A Q) (p : Probe A) (n : Nat) :
    Possible (withoutReturns g) p n g.initial ↔ Stops p g.source n := by
  constructor
  · rintro ⟨w,b,cut,hit⟩
    cases b with
    | pending => exact ⟨w,.pending,cut,hit⟩
    | returned =>
      change (w.foldl g.step (some g.initial)).any (fun _ => false) = true at cut
      cases h : w.foldl g.step (some g.initial) <;> simp [h] at cut
  · rintro ⟨w,b,cut,hit⟩
    exact ⟨w,.pending,g.coherent.earlier w [] b (by simpa using cut),hit⟩

private theorem return_only_pending (a : A) (w : List A) (n : Nat) :
    exposed ⟨a,none⟩ n w .pending = false := by
  induction w generalizing n with
  | nil => cases n <;> rfl
  | cons h t ih =>
    cases n <;> simp [exposed,ResumedClose.stops,ih]

private theorem returns_exact (g : Graph A Q) (p : Probe A) (n : Nat) :
    Possible g ⟨p.review,none⟩ n g.initial ↔ Returns p g.source n := by
  constructor
  · rintro ⟨w,b,cut,hit⟩
    cases b with
    | returned => exact ⟨w,cut,(returned_cut ⟨p.review,none⟩ w n).mp hit⟩
    | pending => simp [return_only_pending] at hit
  · rintro ⟨w,cut,count⟩
    exact ⟨w,.returned,cut,(returned_cut _ _ _).mpr count⟩

/-- When internal stops are unbounded, no continuation can distinguish how
    many reviews precede a normal return. Otherwise both first missing counts
    matter, including zero when the corresponding exit is unreachable. -/
inductive Report where
  | unboundedStops
  | bounded (firstMissingStop : Nat) (firstMissingReturn : Option Nat)
  deriving DecidableEq, Repr

def report [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) : Report :=
  match firstMissing alphabet (withoutReturns g) p with
  | none => .unboundedStops
  | some n => .bounded n (firstMissing alphabet g ⟨p.review,none⟩)

private def Report.stopAt : Report → Nat → Bool
  | .unboundedStops,_ => true
  | .bounded s _,n => decide (n < s)

private def Report.returnAt : Report → Nat → Bool
  | .unboundedStops,_ => false
  | .bounded _ r,n => below r n

private def Describes (p : Probe A) (s : Source A) (a : Report) : Prop :=
  (∀ n, a.stopAt n = true ↔ Stops p s n) ∧
    (∀ bound, a.stopAt bound = false → ∀ n, a.returnAt n = true ↔ Returns p s n)

private theorem report_exact [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) :
    Describes p g.source (report alphabet g p) := by
  have st (n : Nat) := (firstMissing_exact alphabet (withoutReturns g) p n).trans (stops_exact g p n)
  have ret (n : Nat) := (firstMissing_exact alphabet g ⟨p.review,none⟩ n).trans (returns_exact g p n)
  cases h : firstMissing alphabet (withoutReturns g) p with
  | none => simp [report,h,Describes,Report.stopAt,← st,below]
  | some k => simp [report,h,Describes,Report.stopAt,Report.returnAt,← st,← ret,below]

/-- A permanent wait tests internal stops. If the returns differ, append
    enough reviews to put the observation beyond all internal stops in the old
    callback. Only the two local reports are consulted. -/
def Report.separate (old new : Report) : Option Experiment :=
  match old with
  | .unboundedStops => none
  | .bounded stop ret =>
    if new.stopAt stop then some ⟨none,stop⟩ else
      ret.bind fun n => if new.returnAt n then some ⟨some stop,n+stop⟩ else none

private theorem returns_down (p : Probe A) (s : Source A) : Down (Returns p s) := by
  rintro n m le ⟨w,cut,count⟩
  exact ⟨w,cut,Nat.le_trans le count⟩

private theorem before_missing {k : Nat → Prop} (down : Down k) {m n : Nat} (no : ¬k m) (yes : k n) :
    n < m := Nat.lt_of_not_ge (fun le => no (down le yes))

private theorem includes_of_none {p : Probe A} {s t : Source A} {a b : Report}
    (old : Describes p s a) (new : Describes p t b) (ok : a.separate b = none) : Includes p s t := by
  cases a with
  | unboundedStops =>
    have all (n : Nat) := (old.1 n).mp rfl
    exact includes_of_bounds p (fun n _ => all n) (.inl all)
  | bounded stop ret =>
    cases h : b.stopAt stop with
    | true => simp [Report.separate,h] at ok
    | false =>
      have unavailable : ¬Stops p t stop := fun yes => Bool.noConfusion (h.symm.trans ((new.1 _).mpr yes))
      refine includes_of_bounds p (fun n yes => (old.1 n).mp ?_) (.inr ?_)
      · exact decide_eq_true (before_missing (stops_down p t) unavailable yes)
      · have oldRet := old.2 stop (by simp [Report.stopAt])
        intro n yes
        apply (oldRet n).mp
        cases ret with
        | none => rfl
        | some m =>
          have absent : b.returnAt m = false := by
            cases test : b.returnAt m <;> simp_all [Report.separate]
          have miss : ¬Returns p t m := fun seen => Bool.noConfusion (absent.symm.trans ((new.2 stop h m).mpr seen))
          exact decide_eq_true (before_missing (returns_down p t) miss yes)

private theorem separated {p : Probe A} {s t : Source A} {a b : Report}
    (old : Describes p s a) (new : Describes p t b) (permit : s.permits)
    {e : Experiment} (hit : a.separate b = some e) {R : A → Type} (r : R p.review) :
    Allows ((e.context p.review).plug s) (stack p r e.skip) ∧
      ¬Allows ((e.context p.review).plug t) (stack p r e.skip) := by
  rw [experiment_exact p s e r,experiment_exact p t e r]
  cases a with
  | unboundedStops => contradiction
  | bounded stop ret =>
    have noStop {n : Nat} (le : stop ≤ n) : ¬Stops p s n := by
      intro yes
      have lt : n < stop := of_decide_eq_true ((old.1 n).mpr yes)
      omega
    cases test : b.stopAt stop with
    | true =>
      obtain rfl : (⟨none,stop⟩ : Experiment) = e := by simpa [Report.separate,test] using hit
      simp only [transfer_wait]
      exact ⟨⟨permit,noStop (Nat.le_refl _)⟩, fun ok => ok.2 ((new.1 _).mp test)⟩
    | false =>
      cases ret with
      | none => simp [Report.separate,test] at hit
      | some n =>
        cases h : b.returnAt n with
        | false => simp [Report.separate,test,h] at hit
        | true =>
          obtain rfl : (⟨some stop,n+stop⟩ : Experiment) = e := by simpa [Report.separate,test,h] using hit
          have noReturn : ¬Returns p s n := by
            intro yes
            have oldHit := (old.2 stop (by simp [Report.stopAt]) n).mpr yes
            simp [Report.returnAt,below] at oldHit
          simp only [transfer_return]
          exact ⟨⟨permit,fun seen => seen.elim (noStop (by omega)) noReturn⟩,
            fun ok => ok.2 (.inr ((new.2 stop test n).mp h))⟩

variable {P : Type} [DecidableEq Q] [DecidableEq P] (alphabet : Enumeration A)
  (old : Graph A Q) (new : Graph A P) (p : Probe A) {R : A → Type} (r : R p.review)

/-- Replay a rejected comparison with the same caller and typed receiver on both graphs. -/
theorem separate_some {e : Experiment} (found : (report alphabet old p).separate (report alphabet new p) = some e) :
    Allows ((e.context p.review).plug old.source) (stack p r e.skip) ∧
      ¬Allows ((e.context p.review).plug new.source) (stack p r e.skip) :=
  separated (report_exact ..) (report_exact ..) trivial found r

/-- A passing report comparison decides replacement under every surrounding
    choice and sequence for the given review, reply and optional stop. -/
theorem separate_none : (report alphabet old p).separate (report alphabet new p) = none ↔
    Preserves p r old.source new.source := by
  constructor
  · intro ok
    exact preserves_of_includes p (fun _ => trivial) (includes_of_none (report_exact ..) (report_exact ..) ok) r
  · intro all
    cases h : (report alphabet old p).separate (report alphabet new p) with
    | none => rfl
    | some e =>
      obtain ⟨accepted,rejected⟩ := separate_some alphabet old new p r h
      exact False.elim (rejected (all (e.context p.review) (e.coherent _) e.skip accepted))

private theorem Report.equal_iff (a b : Report) : a = b ↔ a.separate b = none ∧ b.separate a = none := by
  cases a with
  | unboundedStops => cases b <;> simp [Report.separate,Report.stopAt]
  | bounded s r =>
    cases b with
    | unboundedStops => simp [Report.separate,Report.stopAt]
    | bounded t u =>
      cases r <;> cases u <;> simp [Report.separate,Report.stopAt,Report.returnAt,below] <;> grind

theorem report_eq_iff : report alphabet old p = report alphabet new p ↔
    Preserves p r old.source new.source ∧ Preserves p r new.source old.source := by
  rw [Report.equal_iff,separate_none alphabet old new p r,separate_none alphabet new old p r]

end Koto.OpenHandler.Discard.Recursive.ReviewContext
