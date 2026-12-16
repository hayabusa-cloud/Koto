import Proof.PortArchive

/-! A fixed suffix orders the barriers to observation. Compute the full
    partition and one column per live request. These columns also answer
    arbitrary subsets of permissions and batches of late completions. -/
namespace Koto.Port.Cut.Handoff.Barrier

open Update

variable {X R : Type} (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs)
  (l : Lifetime.Loans) (b : Cursor) (ops : List Op)

/-- First affected release or delegation, counting from one. A request
    with no effect on this suffix ranks after its last instruction. -/
def rank (q : Lifetime.Key) :=
  ((List.range (ops.length + 1)).find? fun i => (required l b ops i).contains q).getD
    (ops.length + 1)

theorem rank_le (q : Lifetime.Key) {k : Nat} (bound : k ≤ ops.length) :
    rank l b ops q ≤ k ↔ q ∈ required l b ops k := by
  unfold rank
  cases h : (List.range (ops.length + 1)).find? fun i => (required l b ops i).contains q with
  | none =>
    have miss := List.find?_eq_none.mp h k (List.mem_range.mpr (by omega))
    simp at miss
    simp [miss]
    omega
  | some j =>
    obtain ⟨hit,_,earlier⟩ := List.find?_range_eq_some.mp h
    change j ≤ k ↔ _
    constructor
    · intro le
      simp [required] at hit ⊢
      obtain ⟨live,r,mem,loan⟩ := hit
      exact ⟨live,r,mem,loan.imp (fun m => List.take_subset_take_left ops le m)
        (fun m => List.take_subset_take_left ops le m)⟩
    · intro mem
      apply Nat.le_of_not_gt
      intro lt
      simpa [mem] using earlier k lt

/-- A batch is represented by its earliest barrier. Ties are immaterial. -/
def select (batch : List Lifetime.Key) :=
  if h : batch = [] then [] else [batch.minOn (rank l b ops) h]

theorem selected {batch : List Lifetime.Key} (h : batch ≠ []) :
    ∃ q ∈ batch, select l b ops batch = [q] :=
  ⟨_, List.minOn_mem (h := h) (f := rank l b ops), dite_eq_right h⟩

private theorem live {q k} (h : q ∈ required l b ops k) : q ∈ b.ledger.live :=
  (List.mem_filter.mp h).1

private theorem covers (batch : List Lifetime.Key) {k} (hk : k ≤ ops.length) :
    required l b ops k ⊆ outside b.ledger.live batch ↔
      required l b ops k ⊆ outside b.ledger.live (select l b ops batch) := by
  by_cases h : batch = []
  · simp [select,h]
  let q := batch.minOn (rank l b ops) h
  have mem : q ∈ batch := List.minOn_mem
  rw [select,dite_eq_right h]
  constructor
  · intro sub r hr
    refine List.mem_filter.mpr ⟨live l b ops hr,decide_eq_true ?_⟩
    have ne : r ∉ batch := of_decide_eq_true (List.mem_filter.mp (sub hr)).2
    simpa using (show r ≠ q from fun eq => ne (eq.symm ▸ mem))
  · intro sub r hr
    refine List.mem_filter.mpr ⟨live l b ops hr,decide_eq_true ?_⟩
    intro m
    have le : rank l b ops q ≤ rank l b ops r := List.apply_minOn_le_of_mem m
    have req := (rank_le l b ops q hk).mp (Nat.le_trans le ((rank_le l b ops r hk).mpr hr))
    have bad : q ∉ [q] := of_decide_eq_true (List.mem_filter.mp (sub req)).2
    exact bad (by simp)

def index (done : List Lifetime.Key) (x : X) := (label s all l b done x).val

private theorem congruent (d e : List Lifetime.Key)
    (agree : ∀ k, k ≤ s.base.rest.length →
      (required l b s.base.rest k ⊆ d ↔ required l b s.base.rest k ⊆ e)) :
    index s all l b d = index s all l b e := by
  have eq : row s xs l b d = row s xs l b e := by
    funext x
    rw [row,row,List.map_inj_left]
    intro y _
    cases h : depth s x y with
    | none => rfl
    | some k =>
      unfold depth firstGap at h
      have bound : k ≤ s.base.rest.length :=
        Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some h))
      simp [compatible]
      rw [Bool.eq_iff_iff]
      simp
      exact ⟨fun h _ m => (agree k bound).mp (fun _ hm => h _ hm) m,
        fun h _ m => (agree k bound).mpr (fun _ hm => h _ hm) m⟩
  funext x
  simp only [index,label,table,eq]

/-- A receiver may look up any prior using the first missing request.
    It must keep the whole permission set to process later batches. -/
theorem profile (done : List Lifetime.Key) :
    index s all l b done =
      index s all l b (outside b.ledger.live
        (select l b s.base.rest (outside b.ledger.live done))) := by
  apply congruent
  intro k hk
  rw [← covers l b _ _ hk]
  simp only [outside,List.subset_def,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun sub _ h => ⟨live l b _ h,fun e => e.2 (sub h)⟩,
    fun sub _ h => Classical.byContradiction fun ne => (sub h).2 ⟨live l b _ h,ne⟩⟩

/-- The exact conflict test for a packet sent without knowing the prior. -/
theorem conflicts (batch : List Lifetime.Key) (extra : X → R) :
    Works s all l b b.ledger.live batch extra ↔
      ∀ x y, index s all l b (outside b.ledger.live batch) x =
        index s all l b (outside b.ledger.live batch) y → extra x = extra y →
        index s all l b b.ledger.live x = index s all l b b.ledger.live y := by
  have eq := congruent s all l b (b.ledger.live ++ batch) b.ledger.live fun _ _ =>
    ⟨fun _ _ h => live l b _ h,fun _ _ h => List.mem_append.mpr (.inl (live l b _ h))⟩
  rw [last_iff,← eq]
  simp only [Fin.ext_iff,index]

/-- A packet works for the whole batch iff it works for its representative,
    including when an earlier batch already permitted some of its keys. -/
theorem batch_iff (batch : List Lifetime.Key) (extra : X → R) :
    Works s all l b b.ledger.live batch extra ↔
      Works s all l b b.ledger.live (select l b s.base.rest batch) extra := by
  rw [conflicts,conflicts,congruent s all l b _ _ (fun _ hk => covers l b _ batch hk)]

end Koto.Port.Cut.Handoff.Barrier
