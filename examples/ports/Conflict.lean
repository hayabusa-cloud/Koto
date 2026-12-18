import Proof.Audit

/-! Explain one tag of a finite choice by an irreducible group of source rows. -/
open Koto.Port.Choice

namespace Conflict

-- Both the source row within this tag and its answer are numbered from zero.
abbrev Line := Nat × Nat

def atRow (rows : Rows) (i : Nat) := rows[i]?.getD []

-- The frontend computes these indices for all answers in one scan.
def first (rows : Rows) (a : Nat) := rows.findIdx fun r => !r.contains a

/-- Pick the latest first exclusion, retaining only answers its row allows.
    The recursive call lists earlier rows first, as in the source. -/
def walk (rows : Rows) : Nat → List Nat → List Line
  | 0, _ | _ + 1, [] => []
  | n + 1, a :: rest =>
    let live := a :: rest
    let x := live.maxOn (first rows) (by simp [live])
    let i := first rows x
    walk rows n (live.filter (atRow rows i).contains) ++ [(i, x)]

/-- Each line names one answer excluded by that row alone within the report.
    Together the reported rows rule out every candidate. -/
structure Exact (rows : Rows) (live : List Nat) (lines : List Line) : Prop where
  cover : ∀ a ∈ live, ∃ l ∈ lines, a ∉ atRow rows l.1
  witness : ∀ l ∈ lines, l.2 ∈ live ∧ l.1 = first rows l.2 ∧
    l.1 < rows.length ∧ l.2 ∉ atRow rows l.1
  other : lines.Pairwise fun l r =>
    l.1 < r.1 ∧ l.2 ∈ atRow rows r.1 ∧ r.2 ∈ atRow rows l.1
  bound : lines.length ≤ live.length

theorem rejected {rows : Rows} {a : Nat} (h : ¬ Common rows a) :
    first rows a < rows.length ∧ a ∉ atRow rows (first rows a) := by
  have lt : first rows a < rows.length := by
    simpa [first, List.findIdx_lt_length, Common] using h
  refine ⟨lt, ?_⟩
  unfold atRow
  rw [List.getElem?_eq_getElem lt, Option.getD_some]
  simpa [first] using List.findIdx_getElem (w := lt)

theorem earlier {rows : Rows} {i a : Nat} (h : i < first rows a) :
    a ∈ atRow rows i := by
  have lt : i < rows.length := Nat.lt_of_lt_of_le h List.findIdx_le_length
  unfold atRow
  rw [List.getElem?_eq_getElem lt, Option.getD_some]
  simpa using List.not_of_lt_findIdx h

/-- Every iteration removes at least its own witness. The next row must be
    earlier because all answers first excluded at this row are now gone. -/
theorem walk_exact (rows : Rows) (n : Nat) (live : List Nat)
    (bad : ∀ a ∈ live, ¬ Common rows a) (fuel : live.length ≤ n) :
    Exact rows live (walk rows n live) := by
  induction n generalizing live with
  | zero =>
    have : live = [] := by simpa using fuel
    subst live
    constructor <;> simp [walk]
  | succ n ih =>
    cases live with
    | nil => constructor <;> simp [walk]
    | cons a rest =>
      let xs := a :: rest
      let x := xs.maxOn (first rows) (by simp [xs])
      let i := first rows x
      let next := xs.filter (atRow rows i).contains
      have mem : x ∈ xs := List.maxOn_mem
      obtain ⟨lt, no⟩ := rejected (bad x mem)
      have drop : next.length < xs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x, mem, by simpa [i] using no⟩
      have keep (b : Nat) : b ∈ next ↔ b ∈ xs ∧ b ∈ atRow rows i := by simp [next]
      have sub := ih next (fun b hb => bad b ((keep b).mp hb).1)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le drop fuel))
      change Exact rows xs (walk rows n next ++ [(i, x)])
      constructor
      · intro b hb
        by_cases h : b ∈ atRow rows i
        · obtain ⟨l, hl, miss⟩ := sub.cover b ((keep b).mpr ⟨hb, h⟩)
          exact ⟨l, List.mem_append_left _ hl, miss⟩
        · exact ⟨(i, x), by simp, h⟩
      · intro l hl
        rcases List.mem_append.mp hl with prev | here
        · obtain ⟨hb, info⟩ := sub.witness l prev
          exact ⟨((keep _).mp hb).1, info⟩
        · obtain rfl := List.mem_singleton.mp here
          exact ⟨mem, rfl, lt, no⟩
      · refine List.pairwise_append.mpr ⟨sub.other, by simp, ?_⟩
        intro l hl r hr
        obtain rfl := List.mem_singleton.mp hr
        obtain ⟨hb, index, _, miss⟩ := sub.witness l hl
        obtain ⟨inXs, allowed⟩ := (keep _).mp hb
        have le : first rows l.2 ≤ i := List.le_apply_maxOn_of_mem inXs
        have before : l.1 < i := by
          have ne : l.1 ≠ i := fun e => miss (e.symm ▸ allowed)
          omega
        exact ⟨before, allowed, earlier before⟩
      · rw [List.length_append, List.length_singleton]
        exact Nat.lt_of_le_of_lt sub.bound drop

/-- For a covered tag whose rows admit no common rank, one pass per
    declared rank suffices to produce the explanation. -/
theorem explain (rows : Rows) (size : Nat) (bad : ∀ a < size, ¬ Common rows a) :
    Exact rows (List.range size) (walk rows size (List.range size)) :=
  walk_exact rows size _ (fun a h => bad a (List.mem_range.mp h)) (by simp)

-- The three exit rows with no observation, in source order.
theorem exit : walk [[0, 2], [1, 0], [2, 1]] 3 [0, 1, 2] = [(0, 1), (1, 2), (2, 0)] := by decide

#koto_audit explain
#koto_audit exit

end Conflict
