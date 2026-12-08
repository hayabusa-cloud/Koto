import Proof.ReportOrder

/-! Compile receiver counterexamples to a conjunction of sparse report thresholds. -/
namespace Koto.Link.Buffered.Resize.Reports

open Koto.Lifetime.Causal (Below)

private def dominated (a b : Fin n → Nat) : Bool :=
  (List.finRange n).all fun i => decide (a i ≤ b i)

private theorem dominated_iff {a b : Fin n → Nat} : dominated a b = true ↔ Below a b := by
  simp [dominated, Koto.Lifetime.Causal.Below]

private def insert (rows : List (Fin n → Nat)) (r : Fin n → Nat) :=
  if rows.any (dominated r) then rows else r :: rows.filter fun t => !dominated t r

private theorem passes_insert (rows : List (Fin n → Nat)) (r x) :
    Passes (insert rows r) x ↔ Passes rows x ∧ ¬Below x r := by
  unfold insert
  split
  next h =>
    obtain ⟨t,mem,dom⟩ := List.any_eq_true.mp h
    exact ⟨fun pass => ⟨pass,fun below => pass t mem (fun i => Nat.le_trans (below i) (dominated_iff.mp dom i))⟩, And.left⟩
  next =>
    constructor
    · intro pass
      have miss := pass r (by simp)
      refine ⟨?_,miss⟩
      intro t mem below
      by_cases d : dominated t r = true
      · exact miss (fun i => Nat.le_trans (below i) (dominated_iff.mp d i))
      · exact pass t (by simp [mem,d]) below
    · rintro ⟨pass,miss⟩ t mem
      rcases List.mem_cons.mp mem with rfl | keep
      · exact miss
      · exact pass _ (List.mem_filter.mp keep).1

private theorem passes_fold (rows acc : List (Fin n → Nat)) (x) :
    Passes (rows.foldl insert acc) x ↔ Passes acc x ∧ Passes rows x := by
  induction rows generalizing acc with
  | nil => simp [Passes]
  | cons r rows ih =>
    rw [List.foldl_cons,ih,passes_insert]
    simp only [Passes,List.mem_cons,forall_eq_or_imp]
    grind

/-- Retain the maximal rows in receiver order. Equal rows have a single representative. -/
def maxima (rows : List (Fin n → Nat)) := (rows.foldl insert []).reverse

theorem passes_maxima (rows : List (Fin n → Nat)) (x) : Passes (maxima rows) x ↔ Passes rows x := by
  have rev (rs : List (Fin n → Nat)) : Passes rs.reverse x ↔ Passes rs x := by simp [Passes]
  rw [maxima,rev,passes_fold]
  simp [Passes]

private def Apart (a b : Fin n → Nat) := ¬Below a b ∧ ¬Below b a

private theorem apart_insert {rows : List (Fin n → Nat)} (apart : rows.Pairwise Apart) (r) :
    (insert rows r).Pairwise Apart := by
  unfold insert
  split
  · exact apart
  next h =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, apart.filter _⟩
    intro t mem
    obtain ⟨prior,neg⟩ := List.mem_filter.mp mem
    exact ⟨fun rt => h (List.any_eq_true.mpr ⟨_,prior,dominated_iff.mpr rt⟩),
      fun tr => by simp [dominated_iff.mpr tr] at neg⟩

theorem maxima_pairwise (rows : List (Fin n → Nat)) :
    (maxima rows).Pairwise (fun a b => ¬Below a b ∧ ¬Below b a) := by
  have go (xs acc : List (Fin n → Nat)) (h : acc.Pairwise Apart) : (xs.foldl insert acc).Pairwise Apart := by
    induction xs generalizing acc with
    | nil => exact h
    | cons r xs ih => exact ih _ (apart_insert h r)
  exact List.pairwise_reverse.mpr ((go rows [] .nil).imp (fun h => And.symm h))

abbrev Clause (n : Nat) := List (Fin n × Nat)

/-- A row can only be crossed at coordinates below the reachable ceiling. -/
def sparse (ceiling row : Fin n → Nat) : Clause n :=
  (List.finRange n).filterMap fun i => if row i < ceiling i then some (i, row i + 1) else none

def permits (guard : List (Clause n)) (lower : Fin n → Nat) : Bool :=
  guard.all fun clause => clause.any fun (i,k) => decide (k ≤ lower i)

private theorem mem_sparse {ceiling row : Fin n → Nat} {i k} :
    (i,k) ∈ sparse ceiling row ↔ row i < ceiling i ∧ k = row i + 1 := by
  constructor
  · intro mem
    obtain ⟨j,_,found⟩ := List.mem_filterMap.mp mem
    split at found
    next small => cases found; exact ⟨small,rfl⟩
    next => contradiction
  · rintro ⟨small,rfl⟩
    exact List.mem_filterMap.mpr ⟨i,by simp,by simp [small]⟩

theorem permits_sparse (rows : List (Fin n → Nat)) {ceiling lower : Fin n → Nat}
    (credible : Below lower ceiling) :
    permits (rows.map (sparse ceiling)) lower = true ↔ Passes rows lower := by
  simp only [permits, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, List.any_eq_true, Prod.exists,
    mem_sparse, decide_eq_true_eq, Passes]
  constructor
  · intro ok r mem below
    obtain ⟨i,k,⟨_,rfl⟩,above⟩ := ok r mem
    exact (Nat.not_lt_of_ge (below i)) above
  · intro pass r mem
    apply Classical.byContradiction
    intro missed
    apply pass r mem
    intro i
    exact Nat.le_of_not_gt (fun above => missed ⟨i,r i + 1,⟨Nat.lt_of_lt_of_le above (credible i),rfl⟩,above⟩)

def receiverRows (old next : Capacity) (base : Fin n → Nat) (s : Room n) (history : Fin n → List Turn) :=
  (List.finRange n).filterMap fun b => lastRisk old next base b s (history b)

def guard (old next : Capacity) (base ceiling : Fin n → Nat) (s : Room n) (history : Fin n → List Turn) :=
  (maxima (receiverRows old next base s history)).map (sparse ceiling)

/-- A participant's maximum is read from its complete original schedule. -/
theorem position_bound {old} {s t : Room n} (run : Run old s w t) (base : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true) :
    Below (positions base w) (fun i => positions base (history i) i) := by
  intro i
  obtain ⟨_,late⟩ := checked_schedule (ok i)
  exact Nat.add_le_add_left (((prefix_iff late.path late.stopped w).mp ⟨t,run⟩).2.2 i).length_le _

/-- The published Boolean test accepts exactly the lower reports that
    preserve every compatible continuation of the installed room. -/
theorem guard_iff {old next} {initial : Network n} {s : Room n}
    (reached : Run old ⟨initial,empty⟩ startWord s) (base ceiling lower : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true)
    (credible : Below lower ceiling) :
    Authorized old next s base lower ↔ permits (guard old next base ceiling s history) lower = true := by
  rw [guard,permits_sparse _ credible,passes_maxima,
    authorization_iff reached base lower history (fun i => checked_schedule (ok i))]
  constructor
  · intro safe r mem
    obtain ⟨b,_,found⟩ := List.mem_filterMap.mp mem
    exact safe b r found
  · intro pass b r found
    exact pass r (List.mem_filterMap.mpr ⟨b,by simp,found⟩)

end Koto.Link.Buffered.Resize.Reports
